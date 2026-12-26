#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
JOBS=${VERIFY_JOBS:-2}
case "$JOBS" in
  1|2|3|4) ;;
  *) echo 'VERIFY_JOBS must be 1, 2, 3 or 4' >&2; exit 2 ;;
esac
exec python3 -B scripts/verify.py "$JOBS"
