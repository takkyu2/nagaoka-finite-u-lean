"""One pass. Compile once, then inspect those modules and compare their exports."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import time


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def command(*args):
    return sp.check_output(args, text=True).strip()


def record_tools(out):
    pal = Path(os.environ["PALOMAR"])
    with (out / "tools.log").open("w") as f:
        print(datetime.now(timezone.utc).isoformat(), file=f)
        for exe in ("lean", "lake", "bwrap", "python3"):
            print(command(exe, "--version"), file=f)
        print("PyYAML", command("python3", "-B", "-c", "import yaml; print(yaml.__version__)"), file=f)
        for name in ("LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS", "OMP_NUM_THREADS",
                     "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "PYTHONHASHSEED"):
            print(f"{name}={os.environ[name]}", file=f)
        paths = [Path(os.environ["CON_RON"]), Path(command("which", "bwrap")),
                 pal / "checker-revisions.json", pal / "toolchains.json",
                 *(pal / "scripts" / x for x in (
                     "source_requirements.py", "submission_contract.py", "verify_submission.py"))]
        for path in paths:
            print(sha256(path.read_bytes()).hexdigest(), path, file=f)


def rss_tree(pid):
    """Sample summed VmRSS for our process tree only. Shared mappings can count twice."""
    todo, seen, rss = {pid}, set(), 0
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        proc = Path("/proc") / str(p)
        try:
            m = re.search(r"^VmRSS:\s*(\d+)", (proc / "status").read_text(), re.M)
            if m:
                rss += int(m[1])
            for path in (proc / "task").glob("*/children"):
                try:
                    todo.update(map(int, path.read_text().split()))
                except OSError:
                    pass
        except OSError:
            pass  # A process can exit between enumeration and reading.
    return rss


def run(out, item):
    tag, argv = item
    with (out / f"{tag}.log").open("wb") as log:
        err = (out / "size.log").open("wb") if tag == "inputs" else None
        try:
            cmd = ["/usr/bin/time", "-o", out / f"{tag}.time",
                   "-f", "%e %M %x", *argv]
            sp.run(cmd, stdout=log, stderr=err or sp.STDOUT, check=True)
        finally:
            if err is not None:
                err.close()
    print(f"finished {tag}", flush=True)


def normalize(tag, log, cfg):
    # Preserve raw logs. Remove build timings and normalize set enumeration
    # only after testing the actual warnings, exports, axioms and verdicts.
    names = cfg["theorem_names"]
    allowed = cfg["permitted_axioms"]
    if tag in ("inputs", "registry", "electrons"):
        return log
    if tag in ("build", "comparator"):
        warnings = [s for s in log.splitlines() if s.lower().startswith("warning:")]
        check(all(re.fullmatch(r"warning: Challenge\.lean:\d+:\d+: declaration uses " +
                              chr(96) + "sorry" + chr(96), s) for s in warnings),
              f"Unexpected warning in {tag}")
        check("Sandbox disabled" not in log, "Sandbox disabled")
    if tag == "build":
        check("Build completed successfully" in log, "Missing build result")
        check(len(warnings) == len(names), "Unexpected statement warnings")
        return f"Built Challenge Solution\nChallenge placeholders={len(warnings)} proof warnings=0\n"
    if tag == "axioms":
        rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
        check([n for n, _ in rows] == names, "Missing axiom reports")
        check(all(sorted(a.strip() for a in row.split(",")) == sorted(allowed)
                  for _, row in rows), "Wrong axioms")
        check("warning:" not in log, "Axiom warning")
        return "".join(f"{n} [{' '.join(allowed)}]\n" for n in names)
    if tag == "interface":
        check("warning:" not in log, "Interface warning")
        # Interface.lean checks exact membership of all three axioms per target.
        return re.sub(r", logical basis #\[[^\]]+\]\.", ".", log)
    check(tag == "comparator", "Unknown check")
    exports = re.findall(r"^Exporting #\[(.*)\] from (\w+)$", log, re.M)
    check([m for _, m in exports] == ["Challenge", "Solution"], "Wrong module exports")
    check(all(set(names + allowed) <= set(d.split(", ")) for d, _ in exports),
          "Missing comparison declaration")
    check(re.search(r"^con-ron: accepted [1-9]\d* declarations \(--verified\)$", log, re.M),
          "Missing verified acceptance")
    lines = [s for s in log.splitlines() if s.startswith(("Running ", "con-ron --jobs="))
             or " kernel accepts " in s or s == "Your solution is okay!"]
    return "\n".join(lines) + "\n"


def main(jobs):
    start = time.monotonic()
    cpus = sorted(os.sched_getaffinity(0))[-jobs:]
    os.sched_setaffinity(0, cpus)
    out = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake"))
    print(f"Output {out} jobs={jobs} CPUs={cpus}", flush=True)
    record_tools(out)
    cfg = json.loads(Path("comparator.json").read_text())
    modules = [p.with_suffix("").as_posix().replace("/", ".")
               for d in ("Nagaoka", "FiniteU") for p in sorted(Path(d).glob("*.lean"))]
    (out / "modules.txt").write_text("Solution\n" + "\n".join(modules) + "\n")
    reports = out / "dependencies"
    reports.mkdir()
    py = [sys.executable, "-B"]
    lean = ["lake", "env", "lean", "-j1"]
    lib = command("lean", "--print-prefix") + "/lib/lean/libLake_shared.so"
    first = {
        "inputs": py + ["scripts/inputs.py"],
        "registry": py + ["scripts/registry.py"],
        "electrons": py + ["scripts/electrons.py"],
        "build": ["lake", "build", "Challenge", "Solution"],
    }
    second = {
        "axioms": lean + ["Axioms.lean"],
        "interface": lean + ["--load-dynlib=" + lib, "--run", "scripts/Interface.lean",
                             "comparator.json", out / "modules.txt", reports],
        "comparator": ["scripts/compare.sh"],
    }
    peak = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for stage in [first, second]:
            futures = [pool.submit(run, out, item) for item in stage.items()]
            while not all(f.done() for f in futures):
                peak = max(peak, rss_tree(os.getpid()))
                time.sleep(0.5)
            for f in futures:
                f.result()
    for tag in [*first, *second]:
        actual = out / f"{tag}.out"
        actual.write_text(normalize(tag, (out / f"{tag}.log").read_text(), cfg))
        sp.run(["cmp", f"scripts/expected/{tag}.out", actual], check=True)
        print(f"cmp {tag} OK", flush=True)
    with (out / "resources.log").open("w") as f:
        print("job wall_s max_individual_rss_KiB exit", file=f)
        for tag in [*first, *second]:
            print(tag, (out / f"{tag}.time").read_text().strip(), file=f)
        print(f"total_wall_s={time.monotonic()-start:.2f} sampled_sum_rss_peak_KiB={peak}", file=f)
    print((out / "resources.log").read_text(), end="")
    print("PASS")


if __name__ == "__main__":
    main(int(sys.argv[1]))
