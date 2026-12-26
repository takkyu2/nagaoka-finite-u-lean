"""Run PalomarSubmission's static validators on the standalone project."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from subprocess import check_output
import sys

import yaml

root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
from scripts import source_requirements as sr, submission_contract as sc, verify_submission as vs

assert __debug__ and vs.ROOT == pal
meta = sc.load_formalization_metadata(root / "formalization.yaml")
origin = sc.normalized_provenance(meta)
assert sc.declared_orcids(meta, origin) == ["0009-0002-7439-7066"]
cfg = vs.load_comparator_config(root / "comparator.json")
names = cfg["theorem_names"]
axioms = ["propext", "Classical.choice", "Quot.sound"]
assert cfg == dict(challenge_module="Challenge", solution_module="Solution",
                   theorem_names=names, permitted_axioms=axioms)
assert meta["alignment"]["targets"] == names
status = meta["status"]
assert status["sorry_count"] == status["sorry_in_definitions"] == 0
assert status["axioms"] == axioms
assert status["main_results"] == [
    dict(declaration=n, file="Solution.lean", sorry_count=0, axioms=axioms,
         comparator_config="comparator.json", literature_dependencies=[]) for n in names
]
print(meta["version"], origin["result_origin"], origin["repository_role"])
print(f"targets={len(names)} permitted_axioms={len(axioms)} external_kernels=absent")

lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == meta["project"]["license"] == "Apache-2.0"
assert cff["title"] == meta["project"]["name"]
print("Apache-2.0", sha256(lic.read_bytes()).hexdigest())
tool = (root / "lean-toolchain").read_text().strip()
checker = json.loads((pal / "checker-revisions.json").read_text())["checkers"][tool]
assert checker["binary_sha256"]["con-ron"] == sha256(Path(os.environ["CON_RON"]).read_bytes()).hexdigest()
print("Lean", vs.supported_toolchain(tool), "con-ron", checker["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
for dep in deps:
    repo = root / ".lake/packages" / dep["name"]
    git = ["git", "--no-optional-locks", "-C", str(repo)]
    assert check_output([*git, "rev-parse", "HEAD"], text=True).strip() == dep["revision"]
    assert not check_output([*git, "status", "--porcelain", "-uno"])
print(f"pinned_packages={len(deps)} mathlib={mathlib['revision']}")

info, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert all(i.startswith("Mathlib.") for i in headers[q].imports)
lines = sr.physical_lines(q.read_text())
size = q.stat().st_size
assert lines <= 300 <= vs.MAX_CHALLENGE_LINES and size <= 32768 <= vs.MAX_CHALLENGE_BYTES
print(f"module_files={info['files_checked']} max_lines={max(sr.physical_lines(p.read_text()) for p in files)}")
print(f"Challenge lines={lines} bytes={size} imports={','.join(headers[q].imports)}")

for path in [q, root / "Solution.lean"]:
    targets = ["Hubbard." + n for n in re.findall(r"^theorem (\w+)", path.read_text(), re.M)]
    assert targets == names
for path in files:
    if "scripts" in path.parts[len(root.parts):]:
        continue
    text = path.read_text()
    if path == q:
        assert text.count("\n  sorry\n") == len(names)
        text = text.replace("\n  sorry\n", "\n")
    assert not re.search(
        r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b",
        text), path
    assert "Challenge" not in headers[path].imports
print("proof_sorry=0 native_decide=0 challenge_placeholders=" + str(len(names)))
