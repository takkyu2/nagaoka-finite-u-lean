# Common settings for the Linux checks. Run from the package root.
if [[ $(uname -s) != Linux ]]; then
  echo "Use the prepared Linux runner. No local build was started." >&2
  exit 2
fi
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export PALOMAR="${PALOMAR:-/opt/palomar/PalomarSubmission}"
export CON_RON="${CON_RON:-/opt/palomar/bin/con-ron}"
export LC_ALL=C.UTF-8 TZ=UTC PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset PYTHONOPTIMIZE
if [[ ! -d .lake/packages/mathlib ]]; then
  echo "Prepare the dependencies first, as described in docs/Verification.md." >&2
  exit 2
fi
