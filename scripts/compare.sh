#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
config=$(mktemp .lake/compare-XXXXXXXX.json)
trap 'rm -f -- "$config"' EXIT
python3 -B - "$config" "$CON_RON" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

out, exe = map(Path, sys.argv[1:])
cfg = json.loads(Path("comparator.json").read_text())
if set(cfg) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}:
    raise SystemExit("Unexpected submission configuration")
pin = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
if hashlib.sha256(exe.read_bytes()).hexdigest() != pin:
    raise SystemExit("Expected the Palomar con-ron binary for Lean 4.36.0")
cfg["external_kernels"] = {"con-ron": [str(exe.resolve()), "--jobs=2", "--verified"]}
out.write_text(json.dumps(cfg))
print("con-ron --jobs=2 --verified sha256=" + pin)
PY
lake comparator --config "$config"
