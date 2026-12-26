"""Hash verification inputs, excluding generated reports and baselines."""
from hashlib import sha256
import os
from pathlib import Path
import sys

paths = []
total = 0
for folder, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if d not in (".lake", ".git", "__pycache__")]
    assert all(not (Path(folder) / d).is_symlink() for d in dirs)
    for file in files:
        p = Path(folder) / file
        if p == Path(".git"):
            continue
        assert p.is_file() and not p.is_symlink()
        total += p.stat().st_size
        if p == Path("README.md") or p.parts[0] == "docs" or p.parts[:2] == ("scripts", "expected"):
            assert p.suffix not in (".lean", ".py", ".sh")
            continue
        paths.append(p)
assert total <= 500 * 1024 * 1024
print(f"package_bytes={total} input_files={len(paths)}", file=sys.stderr)
for p in sorted(paths, key=str):
    print(sha256(p.read_bytes()).hexdigest(), p, sep="  ")
