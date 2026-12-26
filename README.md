# Macroscopic Spin Reduction from Two Holes in the Repulsive Square-Lattice Hubbard Model

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves eleven
closed theorems showing that removing exactly two electrons from half filling
in the single-orbital nearest-neighbor repulsive Hubbard model on **every**
even periodic square torus $(\mathbb Z / L\mathbb Z)^2$ with $L \ge 4$ reduces
the total spin by a positive fraction of the system volume in **every** ground
multiplet, uniformly across **all** nonnegative on-site repulsions
$0 \le U/t \le \infty$. At every finite $U/t \ge 0$, all doubly occupied
configurations are retained without truncation; at $U/t = \infty$, the
no-double-occupancy constraint is applied directly in each finite box without
exchanging thermodynamic and strong-coupling limits. All eleven theorems are
proved from first principles using only Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`) and have been verified
locally on Linux by both Lean's default kernel and `con-ron`.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Model and main theorem

Consider spin-1/2 electrons on the periodic two-dimensional square torus
$\Lambda = (\mathbb Z / L\mathbb Z)^2$ of even side $L \ge 4$, with $V = L^2$
sites, one orbital per site, zero magnetic flux, and $N_e = V - 2$ electrons
(exactly two holes). The maximum possible total spin is
$S_{\max} = N_e / 2 = (L^2 - 2)/2$.

The formalization works on the complete $2^{2V}$-dimensional electronic Fock
space with canonical anticommutation relations (CAR) and bare nearest-neighbor
electron hopping $+1$ along each directed bond (proved unitarily equivalent on
every even torus $L \ge 4$ to the conventional hopping $-1$ via an explicit
staggered involution commuting with total spin). Working in units of the
hopping amplitude $t > 0$, write $u = U/t \in [0, \infty]$ (encoded in Lean as
`some v` with $v \ge 0$ for finite repulsion and `none` for the projected
endpoint $u = \infty$). Define the two governing energy scales and the uniform
gap scale by

$$
w = 4 \sin^2(\pi / L),
\qquad
X = \begin{cases}
  V / (1 + u), & 0 \le u < \infty, \\
  0, & u = \infty,
\end{cases}
\qquad
\Delta_* = \frac{w + X}{32768}.
$$

Let $E_0$ denote the lowest total energy in the fixed-charge Hilbert space, let
$E_S$ denote the infimum of the energy expectation over normalized physical
states with total-spin Casimir eigenvalue $\mathbf S^2 = S(S + 1)$, and let
$E_F = E_{S_{\max}}$ denote the minimum energy in the fully spin-polarized
sector.

For every even $L \ge 4$ and every $u \in [0, \infty]$, the main theorem
[`Hubbard.macroscopic_spin_drop`](Challenge.lean#L213) proves simultaneously:

$$
\begin{aligned}
E_F &= -8 + w, \\
0 < \Delta_* &\le E_F - E_0 \le w + 256 X, \\
S_{\max} - S \le 10^{-120} V &\implies E_S - E_0 \ge \Delta_*, \\
\exists S \ge 0 &\quad \text{with nonempty sector and } E_S = E_0, \\
E_S = E_0 &\implies S_{\max} - S > 10^{-120} V.
\end{aligned}
$$

No assumption on ground-state nondegeneracy is required. Moreover,
[`Hubbard.exclusion`](Challenge.lean#L195) establishes the corresponding
quadratic-form lower bound $(E_0 + \Delta_*)\lVert f \rVert^2 \le \langle f, H_u f \rangle$
for every physical state $f$ of definite total spin $S$ with
$S_{\max} - S \le 10^{-120} V$ or fixed down-spin number
$m \le 10^{-120} V$, and
[`Hubbard.ground_vectors`](Challenge.lean#L204) deduces the strict bounds
$S_{\max} - S > 10^{-120} V$ and $m > 10^{-120} V$ for every nonzero ground
eigenstate of definite spin or fixed down-spin count.

Because all inequalities hold at each finite $(L, u)$ separately, no exchange
of limits enters the proof. Along any sequence of even sizes $L \to \infty$
with arbitrary repulsions $u_L \in [0, \infty]$ (including fixed $u$, scaling
regimes $1 + u_L \asymp L^4$ where $w$ and $X$ are comparable, or
$u_L = \infty$), the two-sided bound $16 \le w L^2 \le 64$ implies
$E_F - E_0 \asymp L^{-2} + X_L$, while every minimizing spin multiplet retains
a macroscopic spin-deficit density $\liminf_{L \to \infty} (S_{\max} - S)/L^2 \ge 10^{-120}$.

## Proof overview

1. **Full electronic Fock space and $SU(2)$ spin symmetry.** Taking the fully
   up-polarized state (one up electron per site, zero down electrons) as the
   reference vacuum, configurations $c \subseteq \Lambda \times \lbrace \mathrm{false}, \mathrm{true} \rbrace$
   are specified by the set $A(c)$ of up-electron vacancies (`true`) and the
   set $B(c)$ of down-spin electrons (`false`), with double-occupancy count
   $D(c) = |B(c) \setminus A(c)|$. Fixed electron number $N_e = V - 2$ is
   equivalent to $|A(c)| = |B(c)| + 2$. The formalization verifies all three
   canonical anticommutation relations, complex adjunction, occupation and
   interaction identities, staggered hopping-sign equivalence on even tori,
   attainment of $E_0$ and every nonempty $E_S$, highest-weight reduction via
   iterated raising $S^+$, and exact characterization of all occupied
   nonnegative spin sectors via disjoint singlet insertions.
2. **Preserving the projected block at finite repulsion.** On the
   zero-double-occupancy subspace $P = 1_{D = 0}$, an explicit fermionic
   intertwining map $\mathcal R$ identifies $H_\infty$ with the ordered
   two-hole Hamiltonian from the companion `Nagaoka/` library (recompiled
   verbatim from source). On the full finite-repulsion Fock space, every
   nearest-neighbor hop outside the projected block ($D(c) = D(c') = 0$) is
   weighted by reciprocal charges ($q$ for $\Delta D = +1$, $q^{-1}$ for
   $\Delta D = -1$, and $1$ for $\Delta D = 0$ with $D > 0$), leaving the
   projected block untouched. Applying the elementary quadratic inequality
   $2 \mathrm{Re}(b \bar a) + p |a|^2 + p^{-1} |b|^2 \ge 0$ to reversed edge
   pairs and choosing $q = 1$ for $u < 17$ and $q = 32 / (1 + u)$ for $u \ge 17$
   yields, for every physical state $f$ of fixed down-spin count $m$ and every
   finite $u \ge 0$, the quadratic-form bound
   $\langle f, (H_u + 8) f \rangle \ge (k - 512 m / (1 + u)) \lVert f \rVert^2$
   with $k = 0$ for all $m$ and $k = (255/256) w$ whenever
   $m \le 10^{-120} V$ (using the sharp projected Pauli bound for
   $L \ge 10^{50}$ and the fact that $m = 0$ is the only integer in
   $[0, 10^{-120} L^2]$ for $4 \le L < 10^{50}$, where exact polarization gives
   $k = w$). No double-occupancy Pauli inequality is needed.
3. **Two competing variational bounds.** Lifting the spiral descent state from
   the projected subspace gives the uniform upper bound
   $E_0 + 8 \le (127/128) w$ at all $u \in [0, \infty]$. For even $L \ge 8$ and
   finite $u \ge 0$, partitioning the torus into two strips of width
   $a = \lfloor L/4 \rfloor + 1$ (each carrying one sine-mode up vacancy with a
   nodal boundary column) and $M_d = (L - 2a) L / 2 \ge V / 8$ vertical dimers
   (each carrying a fixed down electron on the odd site and a two-component
   up-vacancy orbital $(1, -r)$ where $(u + r) r = 1$ and $r \ge (1 + u)^{-1}$)
   produces a product trial state whose exact support action yields
   $E_0 + 8 \le 12 w - X / 8$. For $L = 4, 6$ and at $u = \infty$, the same
   inequality follows directly from the spiral bound.
4. **Uniform convex combination.** Combining the two upper bounds with fixed
   weights $3999/4000$ and $1/4000$ leaves a uniform positive margin at least
   $\Delta_* = (w + X)/32768$ below the high-spin lower bound
   $(255/256) w - 512 \cdot 10^{-120} X$ across the entire half-line
   $0 \le u < \infty$ and its projected endpoint $u = \infty$, including the
   crossover regime $1 + u \asymp L^4$.

## Reading the formal specification

The independent specification [Challenge.lean](Challenge.lean) (224 physical
lines, 10,499 bytes) imports only three targeted `Mathlib` modules, defines all
51 model declarations in the `Hubbard` namespace, and places one intentional
`by sorry` placeholder at each of the eleven target theorems.

* **Fock-space encoding and real pairing.** Modes `(x, s)` are ordered with
  down-spin creation (`s = false`) before up-vacancy creation (`s = true`) at
  each site `rank x = x.1.val * L + x.2.val`. The bilinear form
  [`pair f g`](Challenge.lean#L88) takes the real part of the Hermitian inner
  product $\sum_c f(c)\overline{g(c)}$; because every operator is
  $\mathbb C$-linear, adjunction under `pair` is equivalent to full complex
  adjunction, and [`energy u f`](Challenge.lean#L90) equals the exact real
  Rayleigh expectation $\langle f, H_u f \rangle$.
* **Finite repulsion vs. projected endpoint.** The parameter `u : Option ℝ`
  encodes finite repulsion via `some v` (with `hu : 0 ≤ u.getD 0` imposing
  $v \ge 0$, retaining every doublon count $D(c) \ge 0$) and infinite repulsion
  via `none` (imposing $D(c) = 0$ directly and setting $X = 0$).
* **Total-spin operator, negative roots, and empty sectors.** Globally,
  [`Sz L`](Challenge.lean#L81) is defined as the diagonal operator
  $S_{\max} - |B(c)|$; [`electronic_model`](Challenge.lean#L133) proves that it
  agrees with $\frac{1}{2}\sum_x (n_{x,\uparrow} - n_{x,\downarrow})$ on every
  `Physical u` state. The predicate [`Spin S`](Challenge.lean#L87) and sector
  minimum [`ES L u S`](Challenge.lean#L96) are defined for all real $S \in \mathbb R$
  via the Casimir eigenvalue $S(S + 1)$; physical total spins are the
  nonnegative roots $S \ge 0$, classified completely by
  [`finite_spectrum`](Challenge.lean#L160). For $L \ge 4$, the condition
  $S_{\max} - S \le 10^{-120} L^2$ forces $S > 0$, while any negative root
  automatically satisfies $S_{\max} - S > S_{\max} > 10^{-120} L^2$. On empty
  sectors, Lean's real infimum `Real.sInf ∅` equals $0$; since $E_0 < -4 < 0$,
  no empty sector can minimize $E_0$.

## Verified theorems

All eleven comparison targets in [comparator.json](comparator.json) lie in the
`Hubbard` namespace. The proof library under `FiniteU/`, `Nagaoka/`, and
[Solution.lean](Solution.lean) is built from an independent copy of the 51
model declarations and never imports `Challenge.lean`.

| Theorem | Specification | Proof | Primary implementation modules | Verified content |
| --- | --- | --- | --- | --- |
| `Hubbard.canonical_electrons` | [Challenge](Challenge.lean#L121) | [Solution](Solution.lean#L12) | [Model](FiniteU/Model.lean), [CAR](FiniteU/CAR.lean), [Adjoint](FiniteU/Adjoint.lean) | Site count $L^2$, Fock dimension $2^{2L^2}$, four distinct nonzero shifts, adjunction, and all three CAR ($L \ge 4$). |
| `Hubbard.electronic_model` | [Challenge](Challenge.lean#L133) | [Solution](Solution.lean#L26) | [Numbers](FiniteU/Numbers.lean) | Equivalence of `Physical u` with $N_e = L^2 - 2$ (plus $D = 0$ at `none`), interaction $\sum_x n_{x,\uparrow} n_{x,\downarrow} = D$, physical $2 S^z$, and compression $C_\infty H_u C_\infty = H_\infty$. |
| `Hubbard.staggered_sign` | [Challenge](Challenge.lean#L143) | [Solution](Solution.lean#L36) | [Gauge](FiniteU/Gauge.lean) | Explicit staggered unitary involution commuting with $\mathbf S^2$, preserving `Physical u` and norm, and intertwining $H_u(+T)$ with $H_u(-T)$ for even $L \ge 4$. |
| `Hubbard.spin_symmetry` | [Challenge](Challenge.lean#L151) | [Solution](Solution.lean#L46) | [Forms](FiniteU/Forms.lean), [Bilinear](FiniteU/Bilinear.lean), [Symmetry](FiniteU/Symmetry.lean) | Self-adjointness of $H_u$, adjunction $(S^+)^\dagger = S^-$, and commutation of $S^+, S^-, \mathbf S^2$ with $H_u$ across Fock space. |
| `Hubbard.finite_spectrum` | [Challenge](Challenge.lean#L160) | [Solution](Solution.lean#L55) | [Variational](FiniteU/Variational.lean), [Singlets](FiniteU/Singlets.lean), [Sectors](FiniteU/Sectors.lean) | Attainment of $E_0$ and every nonempty $E_S$, exact classification of nonempty nonnegative spin sectors ($2m + 2 \le L^2$, $S = S_{\max} - m$), and existence of a minimizing spin sector. |
| `Hubbard.highest_weight` | [Challenge](Challenge.lean#L169) | [Solution](Solution.lean#L65) | [Highest](FiniteU/Highest.lean) | Selection of a magnetic component of any nonzero eigenstate and iterated raising to a nonzero highest-weight eigenstate of the same energy and spin $S_{\max} - m \ge 0$. |
| `Hubbard.finite_repulsion` | [Challenge](Challenge.lean#L179) | [Solution](Solution.lean#L75) | [Moves](FiniteU/Moves.lean), [Degree](FiniteU/Degree.lean), [Schur](FiniteU/Schur.lean), [Lower](FiniteU/Lower.lean) | Finite-repulsion quadratic-form lower bounds at all $v \ge 0$ and fixed down-spin count $m$: coarse bound $-512 m/(1+v)$ and dilute bound $(255/256) w - 512 m/(1+v)$ for $m \le 10^{-120} L^2$. |
| `Hubbard.energy_bounds` | [Challenge](Challenge.lean#L187) | [Solution](Solution.lean#L83) | [Polarized](FiniteU/Polarized.lean), [Envelope](FiniteU/Envelope.lean), [TrialEnergy](FiniteU/TrialEnergy.lean) | Exact polarized value $E_F + 8 = w$, global lower bound $E_0 + 8 \ge -256 X$, and two variational upper bounds $(127/128) w$ and $12 w - X/8$ for even $L \ge 4$. |
| `Hubbard.exclusion` | [Challenge](Challenge.lean#L195) | [Solution](Solution.lean#L91) | [Gap](FiniteU/Gap.lean) | Uniform quadratic-form lower bound $(E_0 + \Delta_*)\lVert f \rVert^2 \le \langle f, H_u f \rangle$ for arbitrary physical vectors with $m \le 10^{-120} L^2$ or $S_{\max} - S \le 10^{-120} L^2$. |
| `Hubbard.ground_vectors` | [Challenge](Challenge.lean#L204) | [Solution](Solution.lean#L100) | [Gap](FiniteU/Gap.lean) | Strict macroscopic spin reduction $S_{\max} - S > 10^{-120} L^2$ and $m > 10^{-120} L^2$ for every nonzero ground eigenstate of definite spin or fixed down-spin count. |
| `Hubbard.macroscopic_spin_drop` | [Challenge](Challenge.lean#L213) | [Solution](Solution.lean#L109) | [Gap](FiniteU/Gap.lean), [Solution](Solution.lean) | Unified statement combining $E_F + 8 = w$, $0 < \Delta_* \le E_F - E_0 \le w + 256 X$, sector gap $E_S - E_0 \ge \Delta_*$, existence of a minimizing sector, and $S_{\max} - S > 10^{-120} L^2$ for every minimizing spin sector. |

Additional internal modules handle the projected intertwining map
([Projected](FiniteU/Projected.lean), [Isometry](FiniteU/Isometry.lean),
[Strings](FiniteU/Strings.lean), [Intertwine](FiniteU/Intertwine.lean),
[Electronic](FiniteU/Electronic.lean)) and the two-strip and dimer trial
construction ([Geometry](FiniteU/Geometry.lean), [Labels](FiniteU/Labels.lean),
[Support](FiniteU/Support.lean), [Orbitals](FiniteU/Orbitals.lean),
[Product](FiniteU/Product.lean)). See [docs/Proof.md](docs/Proof.md) for a
self-contained mathematical guide.

## Scope and limitations

All bounds are derived analytically over Mathlib and checked directly by the
Lean kernel; no floating-point arithmetic, numerical diagonalization, or
external theorem enters any proof. The following questions remain outside the
scope of this formalization:

* **Full excitation gap and exact ground-state spin:** $\Delta_* = (w + X)/32768$
  bounds the energy separation of the specified high-spin sectors from $E_0$;
  the theorems do not determine the unconstrained first excitation gap above
  $E_0$, whether the ground state is a spin singlet ($S = 0$), or the exact
  limiting spin density.
* **Optimality of constants:** the explicit witnesses $10^{-120}$ and $1/32768$
  establish unconditional uniform bounds across all even $L \ge 4$ and all
  $0 \le u \le \infty$, rather than tight numerical thresholds.
* **Other geometries and regimes:** $L = 2$ (where opposite nearest-neighbor
  shifts coincide), odd $L$, two-hole binding across different electron
  numbers, higher dimensions, arbitrary hole counts, positive hole densities,
  and finite temperature lie outside the theorem statements.

## Verification

Verification requires x86-64 Linux, Lean 4.36.0, and the pinned Mathlib v4.36.0
specified in [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json), together with `elan`, Python 3.12+
with PyYAML, Bash, Git, GNU coreutils, `cmp`, GNU `/usr/bin/time`, and `bwrap`
(bubblewrap). From the repository root on Linux, populate the pinned Mathlib
cache and run the single-pass verification script:

```bash
VERIFY_JOBS=4 scripts/verify.sh
```

This builds `Challenge` and `Solution` once from a clean build directory,
audits all 1,760 local kernel declarations and 51 model definitions via
[`scripts/Interface.lean`](scripts/Interface.lean), runs exact integer
occupation checks ([`scripts/electrons.py`](scripts/electrons.py)), verifies
Palomar static rules ([`scripts/registry.py`](scripts/registry.py)), runs
sandboxed dual-kernel comparison via [`scripts/compare.sh`](scripts/compare.sh)
with Lean's default kernel and `con-ron --jobs=2 --verified`, and compares all
seven deterministic outputs against [`scripts/expected/`](scripts/expected/).
To verify archived digests offline without invoking Lean:

```bash
sha256sum -c scripts/expected/inputs.out
(cd docs/verification && sha256sum -c SHA256SUMS)
```

See [docs/Verification.md](docs/Verification.md) for measured Linux timings,
memory usage, per-theorem dependency closures, and exact integrity hashes.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). The fifty projected
modules under [`Nagaoka/`](Nagaoka/) are included verbatim from Kou Misaki's
Apache-2.0 infinite-U formalization
[`nagaoka-two-holes-lean`](https://github.com/takkyu2/nagaoka-two-holes-lean/tree/9eece8513aefb6923fd75844b3d1456f997b5cc7)
([Zenodo](https://doi.org/10.5281/zenodo.25562090)), and
[`scripts/Interface.lean`](scripts/Interface.lean) is adapted from that
repository. Under the author's research direction and specification review,
OpenAI Codex developed the finite-repulsion proofs, verification scripts, and
initial documentation. No theorem from any background physics paper is assumed
as an external dependency, and the checks recorded here constitute a local
self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` for a
mechanical preflight dry run once the repository is public.
