# Verification record

**Local result on 2026-12-26 UTC** -- [PASS](verification/verify.log) in a
single clean run with `VERIFY_JOBS=4` on x86-64 Linux. The
[sandboxed comparison](verification/comparator.log) exported all eleven targets
from both independent modules (`Challenge` and `Solution`); Palomar's selected
`con-ron --jobs=2 --verified` accepted **30,065 declarations**, and Lean's
default kernel accepted the solution. All seven deterministic baseline
comparisons passed. Subsequent standalone repository packaging translated
`README.md` to English, refined metadata in `formalization.yaml` and
`CITATION.cff`, updated `docs/Proof.md` and `docs/Verification.md`, added the
GitHub Actions preflight workflow, and synchronized
[`scripts/expected/inputs.out`](../scripts/expected/inputs.out) while leaving
all **84 Lean source files** (`Lean SHA256` below), `comparator.json`,
`LICENSE`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, all
verification scripts, and all twelve archived Linux verification logs under
`docs/verification/` byte-for-byte unchanged. This record is a local
self-assessment; it makes no claim of hosted CI execution, registry acceptance,
or independent peer review.

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Submitted configuration](../comparator.json) ·
[Input hashes](../scripts/expected/inputs.out) ·
[Record hashes](verification/SHA256SUMS)

## Integrity fingerprints

* **Lean source fingerprint (84 `.lean` files, byte-identical to the Linux
  verification build):**
  `66a9152c60f69a1bd09f3758eb0f3cb4e54c427e4427b8f9ba331fa4581761c5`
  (SHA-256 of the sorted `sha256sum` listing of all 84 `.lean` files).
* **License (`LICENSE`, official Apache-2.0):**
  `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`.
* **Verification inputs manifest (`scripts/expected/inputs.out`):** covers all
  100 non-documentation, non-baseline verification inputs (the 84 Lean files
  plus `CITATION.cff`, `LICENSE`, `comparator.json`, `formalization.yaml`,
  `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `.gitignore`,
  `.github/workflows/palomar-preflight.yml`, and the 7 scripts under
  `scripts/`; SHA-256 of `scripts/expected/inputs.out`:
  `92f8631c5877fcbd3cff9f772731f6dba83016cd503cc19543a0aaea2479c90f`). To verify
  offline without invoking Lean:

```bash
sha256sum -c scripts/expected/inputs.out
(cd docs/verification && sha256sum -c SHA256SUMS)
```

## Reproduce on Linux

Clone this standalone repository on x86-64 Linux and start from the repository
root with no preexisting `.lake/build` directory for a clean project build.
The archived run on 2026-12-26 UTC executed on an x86-64 Linux host with
existing Mathlib dependency caches preserved and `.lake/build` emptied prior to
the run.

The [tool record](verification/tools.log) records the exact versions and binary
or source digests of Lean, Lake, Python, PyYAML, `bubblewrap`, `con-ron`, and
the `PalomarSubmission` validation modules used in that run. The pinned
dependencies in [lake-manifest.json](../lake-manifest.json) include Mathlib
revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Required tools on x86-64 Linux: the toolchain named in
[lean-toolchain](../lean-toolchain) (`leanprover/lean4:v4.36.0`), Python 3.12+
with PyYAML, Bash, Git, GNU coreutils, `cmp`, GNU `/usr/bin/time`, and `bwrap`
with user namespaces enabled. [`scripts/env.sh`](../scripts/env.sh) defaults to
installed Palomar tools under `/opt/palomar`; if relocated, set `PALOMAR` to a
`PalomarSubmission` checkout and `CON_RON` to the `con-ron` executable matching
the SHA-256 pinned in [`scripts/compare.sh`](../scripts/compare.sh) and
Palomar's `checker-revisions.json` entry for `leanprover/lean4:v4.36.0`
(`v4.37.0-rc2`).

On a fresh Linux checkout, materialize the pinned packages and the required
Mathlib cache once:

```bash
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
mapfile -t modules < <(awk '/^public import Mathlib\./ {print $3}' Nagaoka/*.lean FiniteU/*.lean | LC_ALL=C sort -u)
lake exe cache get "${modules[@]}"
```

Then run the complete single-pass verification once:

```bash
VERIFY_JOBS=4 scripts/verify.sh
```

[`scripts/verify.sh`](../scripts/verify.sh) defaults to two jobs and accepts
`VERIFY_JOBS` in `1..4`. [`scripts/verify.py`](../scripts/verify.py) caps CPU
affinity to `VERIFY_JOBS` cores, launches each check once, writes logs to a
fresh `.lake/verify-*/` directory, and checks all seven normalized outputs with
`cmp` in fixed order:

1. **Stage 1 (parallel):** input inventory (`scripts/inputs.py`), Palomar
   static validation (`scripts/registry.py`), exact integer occupation tests
   (`scripts/electrons.py`), and a clean `lake build Challenge Solution`.
2. **Stage 2 (parallel):** `#print axioms` (`Axioms.lean`), the full
   declaration and model-definition audit (`scripts/Interface.lean`), and
   sandboxed dual-kernel comparison (`scripts/compare.sh`).
3. **Deterministic comparison:** compare all seven normalized outputs against
   [`scripts/expected/`](../scripts/expected/) byte-for-byte. Raw build
   progress and wall times are archived separately under
   [`docs/verification/`](verification/).

To run Lake Comparator alone on a prepared checkout, invoke
`scripts/compare.sh`. That script creates a temporary configuration copy inside
`.lake/` adding only `con-ron --jobs=2 --verified` alongside Lean's built-in
default kernel, invokes `lake comparator --config "$config"`, and removes the
temporary file on exit. The committed [`comparator.json`](../comparator.json)
contains no `external_kernels` key.

## What was checked

| Evidence | Scope and result |
| --- | --- |
| [Input manifest](../scripts/expected/inputs.out) | SHA-256 digests of all 100 proof, configuration, license, citation, workflow, and verification-script inputs. Documentation, logs, and expected baselines are excluded from this manifest. |
| [Registry](verification/registry.log) | Local `PalomarSubmission` static validation of v0.4 metadata, provenance (`source-based` / `substantive-development`), ORCID format and checksum, `comparator.json`, official Apache-2.0 `LICENSE`, toolchain, source rules, and all 9 pinned Lake package checkouts. |
| [Clean build](verification/build.log) | All 81 solution modules (`Solution.lean`, 30 `FiniteU/*.lean`, 50 `Nagaoka/*.lean`) built with 0 warnings; only the independent `Challenge.lean` emitted the 11 expected `sorry` warnings. |
| [Public axioms](verification/axioms.log) | Each of the 11 theorems depends exclusively on `propext`, `Classical.choice`, and `Quot.sound`. |
| [Interface audit](verification/interface.log) | Audited all 1,760 local kernel declarations in `Solution` (1,476 theorems and 272 definitions, plus generated auxiliaries and private declarations) and all 59 declarations in the `Challenge` model; all 51 named model definitions match body-for-body and type-for-type across independent environments. |
| [Kernel comparison](verification/comparator.log) | Exact public export lists on both `Challenge` and `Solution`, `con-ron --jobs=2 --verified` acceptance of 30,065 declarations, and Lean default kernel acceptance under the Linux bubblewrap sandbox. |
| [Exact occupation calculations](verification/electrons.log) | Two independent pure-integer tests of CAR hopping signs, staggered signs, row counts, and the dimer-strip trial Rayleigh quotient. |

The independent specification [`Challenge.lean`](../Challenge.lean) has **224
physical lines** and **10,499 bytes**, importing only three `Mathlib` modules
(`Mathlib.Analysis.Complex.Basic`,
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, and
`Mathlib.Data.ZMod.Basic`), well inside both Palomar's hard limits (1,000 lines
/ 100 KiB) and preferred review limits (300 lines / 32 KiB). Across the entire
repository, all 84 Lean files carry `module` headers and the longest file has
224 physical lines (hard limit: 10,000 lines).

The proof library and model definitions have **zero `sorry`**, **zero custom
axioms**, **zero `unsafe` or `partial` declarations**, and **zero
`native_decide`**. Only the eleven comparison target slots in `Challenge.lean`
contain intentional `sorry` placeholders, and `Challenge` is absent from the
transitive import closure of `Solution`.

## Dependency closures

Every comparison target depends exclusively on `propext`, `Classical.choice`,
and `Quot.sound`. The local audit
([`docs/verification/interface.log`](verification/interface.log)) recorded the
in-memory transitive declaration counts for all eleven targets (sorted digests
of the full and project-local dependency lists are archived in
[`docs/verification/dependencies.sha256`](verification/dependencies.sha256),
and the local closure of `Hubbard.macroscopic_spin_drop` is listed in
[`docs/verification/main.local`](verification/main.local)):

| Target | Total transitive declarations | Project-local declarations |
| --- | ---: | ---: |
| `Hubbard.canonical_electrons` | 9,636 | 58 |
| `Hubbard.electronic_model` | 15,827 | 97 |
| `Hubbard.staggered_sign` | 16,070 | 141 |
| `Hubbard.spin_symmetry` | 16,314 | 155 |
| `Hubbard.finite_spectrum` | 29,670 | 426 |
| `Hubbard.highest_weight` | 16,626 | 192 |
| `Hubbard.finite_repulsion` | 30,031 | 767 |
| `Hubbard.energy_bounds` | 30,347 | 951 |
| `Hubbard.exclusion` | 30,925 | 1,343 |
| `Hubbard.ground_vectors` | 30,929 | 1,347 |
| `Hubbard.macroscopic_spin_drop` | 30,944 | 1,362 |

The main theorem's project-local dependency list includes
`Hubbard.pull_energy`, `Nagaoka.explicit_pauli`, `Hubbard.finite_lower`, and
`Hubbard.Trial.dimer_trial`. Note that the in-memory declaration traversal in
`Interface.lean` and the serialized export count checked by `con-ron` (30,065
declarations) count different representations.

## Exact occupation tests

[`scripts/electrons.py`](../scripts/electrons.py) uses only exact Python
integer arithmetic in the standard electron wedge basis (no floating point, no
random sampling, and no input to any Lean proof):

* At $L = 4, N_e = 14$, it enumerates all 9,080 configurations with $m = 0$ or
  $m = 1$ down electrons, checks the reference-vacuum CAR hopping sign against
  the direct wedge-basis parity on every allowed nearest-neighbor hop, checks
  the staggered involution sign, and verifies the three $\Delta D$ row bounds.
  Across 129,920 directed hops, 11,648 decrease $D$, 106,624 preserve $D$, and
  11,648 increase $D$.
* At $L = 8, N_e = 62, u = 3/2$, the two nonzero strip amplitudes coincide and
  $r = 1/2$. Dropping the common strip factor and scaling by $2^8$ yields a
  trial state with 65,536 nonzero integer coefficients and squared norm
  $100{,}000{,}000$. Applying the full nearest-neighbor electron matrix gives
  $2 (T \psi)_c + 3 D(c) \psi_c = -20 \psi_c$ at every supported configuration,
  confirming the exact Rayleigh quotient $-10$.

## Resources and limits

The [measured Linux wall time](verification/resources.log) for the entire
`VERIFY_JOBS=4 scripts/verify.sh` run was **150.57 s**, comprising 101.12 s for
the clean project build and 48.78 s for the complete sandboxed comparison
(so the `con-ron` replay itself took well under 48.78 s). Individual job peak
RSS values measured by GNU `/usr/bin/time` were at most 4.36 GiB (`interface`:
4,569,328 KiB; `build`: 1,677,904 KiB; `comparator`: 510,132 KiB); the largest
half-second sampled sum of process VmRSS across concurrent workers was
9,416,632 KiB (about 8.98 GiB, which can double-count shared mappings). These
observations are local Linux VM measurements with cached Mathlib dependencies
and fit comfortably within Palomar's `16x32` hosted budget (31.4 GiB RAM,
350 minutes overall, 60 minutes for initial `con-ron`).

The tracked standalone repository checkout is well under 1 MiB (compared with
Palomar's 500 MiB public checkout limit).
