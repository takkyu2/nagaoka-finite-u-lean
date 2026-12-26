# Proof guide for the two-hole all-repulsion Hubbard theorem

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Eleven proven statements](../Solution.lean) · [Verification record](Verification.md)

Let $\Lambda = (\mathbb Z / L\mathbb Z)^2$ with $L$ even and $L \ge 4$, $V = L^2$,
and $N_e = V - 2$. Work at zero temperature in units of the positive hopping
magnitude $t > 0$. Write $S_{\max} = N_e / 2 = (V - 2)/2$, $\delta = 10^{-120}$,
$w = 4 \sin^2(\pi / L)$, and $X = V / (1 + u)$ for finite $u = U/t \ge 0$, with
$X = 0$ at the hard-constraint endpoint $u = \infty$. The main theorem
[`Hubbard.macroscopic_spin_drop`](../Solution.lean#L109) establishes

$$
\begin{aligned}
E_F &= -8 + w, \\
S_{\max} - S \le \delta V &\implies E_S - E_0 \ge (w + X) / 32768, \\
(w + X) / 32768 &\le E_F - E_0 \le w + 256 X.
\end{aligned}
$$

A physical minimizing spin sector exists, and every minimizing multiplet
satisfies $S_{\max} - S > \delta V$. In particular, accidental ground-state
degeneracy never requires selecting a preferred ground multiplet. All bounds
hold separately at each finite size $L$ and repulsion $u \in [0, \infty]$, with
no exchange of thermodynamic, low-temperature, or strong-coupling limits.

## 1. Electrons and spin

The [model](../FiniteU/Model.lean) represents the full electronic Fock space by
complex functions on all subsets of $\Lambda \times \lbrace \mathrm{false}, \mathrm{true} \rbrace$.
The reference configuration has one up electron at every site and no down
electrons. A bit in channel `true` removes an up electron, while a bit in
channel `false` adds a down electron. Writing $A(c)$ and $B(c)$ for the sets of
sites carrying these respective bits, the four single-site states are:

| $1_{A}(x)$ | $1_{B}(x)$ | Physical occupation at $x$ |
| --- | --- | --- |
| $0$ | $0$ | singly occupied up ($\uparrow$) |
| $1$ | $0$ | empty ($0$) |
| $0$ | $1$ | doubly occupied ($\uparrow\downarrow$) |
| $1$ | $1$ | singly occupied down ($\downarrow$) |

Sites are linearly ordered by $\mathrm{rank}(x) = x_1 L + x_2$ with coordinates
in $[0, L)$, and channel `false` (down) precedes channel `true` (up vacancy) at
each site via $\mathrm{index}(x, s) = 2\,\mathrm{rank}(x) + s$. Toggling a mode
contributes the Jordan--Wigner sign $(-1)^{\# \text{ earlier bits}}$. Exchanging
excitation creation and annihilation for channel `true` yields the physical
electron creation and annihilation operators $c^\dagger_{x,\sigma}$ and
$c_{x,\sigma}$. The [CAR](../FiniteU/CAR.lean) and
[adjoint](../FiniteU/Adjoint.lean) modules verify all three canonical
anticommutation relations and adjunction on the $2^{2V}$-dimensional Fock
space. All operators are $\mathbb C$-linear; `pair` is the real part of the
Hermitian inner product, which determines full complex adjunction (by testing
against $\mathrm i g$) and exact real quadratic forms for self-adjoint
operators.

The [number identities](../FiniteU/Numbers.lean) prove
$N_e = V - |A| + |B|$ and
$D = |B \setminus A| = \sum_x n_{x,\uparrow} n_{x,\downarrow}$. Thus the
two-hole charge condition $N_e = V - 2$ is equivalent to $|A| = |B| + 2$, and
there are $|A \setminus B| = D + 2$ empty sites. For `some u` the projection
$C_u$ enforces only this electron-number condition (including at $u = 0$),
retaining every doublon count $D \ge 0$; for `none` the projection $C_\infty$
also enforces $D = 0$. For $L \ge 4$, the four nearest-neighbor shifts
$\lbrace \pm e_1, \pm e_2 \rbrace$ are distinct and nonzero, so each directed
bond occurs once in

$$
T = \sum_{a \in \lbrace \pm e_1, \pm e_2 \rbrace} \sum_{x, \sigma} c^\dagger_{x, \sigma} c_{x + a, \sigma},
\qquad
H_u = C_u (T + u D) C_u,
\qquad
H_\infty = C_\infty T C_\infty.
$$

The projections embed operators acting on the physical subspace as endomorphisms
of the full Fock space, while variational domains are always restricted to the
physical unit sphere. The compression identity $C_\infty H_u C_\infty = H_\infty$
holds for every `u : Option ℝ`. On every even torus $L \ge 4$, the
[staggered transformation](../FiniteU/Gauge.lean) multiplies each configuration
$c$ by $\prod_{(x, s) \in c} (-1)^{x_1 + x_2}$. This diagonal involution
preserves the physical subspace and norm, commutes with the spin Casimir, and
intertwines $H_u$ with the conventional negative-hopping Hamiltonian
$C_u (-T + u D) C_u$, including bonds wrapping across the periodic boundaries.

Define $S^+ = \sum_x c^\dagger_{x,\uparrow} c_{x,\downarrow}$ and
$S^- = (S^+)^\dagger$. Globally, $S^z$ is defined as the diagonal operator
$S_{\max} - |B|$, and $\mathbf S^2 = S^- S^+ + S^z (S^z + 1)$. On the
fixed-charge subspace `Physical u`,
[`Hubbard.electronic_model`](../Solution.lean#L26) proves
$2 S^z = \sum_x (n_{x,\uparrow} - n_{x,\downarrow})$. The
[bilinear bracket](../FiniteU/Bilinear.lean) and
[spin symmetry](../FiniteU/Symmetry.lean) modules prove $[S^+, S^-] = 2 S^z$ on
the physical subspace together with commutation of $S^+$, $S^-$, $\mathbf S^2$,
and magnetic-weight projections with $H_u$ across Fock space.

### Attainment, highest weights, and occupied spin sectors

The compactness argument in [Variational](../FiniteU/Variational.lean) applies
to the full physical unit sphere and every nonempty Casimir sector. If a unit
vector $f$ minimizes the energy at $e$, its residual $g = (H_u - e) f$ lies in
the same subspace. Assuming $g \ne 0$, put
$a = \langle g, (H_u - e) g \rangle \ge 0$ and $\tau = \lVert g \rVert^2 / (a + 1)$.
Testing the variational inequality at $f - \tau g$ yields
$2 \lVert g \rVert^2 \le \tau a < \lVert g \rVert^2$, a contradiction. Thus
every minimizer is an eigenstate, with no a priori norm bound on $u$ required.

For any nonzero physical eigenstate $f$ of energy $e$, pick a nonzero component
of fixed $|B| = i$ and iterate $S^+$ until the next application annihilates it;
each step decreases $|B|$ by $1$. The
[highest-weight construction](../FiniteU/Highest.lean) yields a nonzero
physical eigenstate $g$ of the same energy $e$ with $|B| = m$ and $S^+ g = 0$.
Then $\lVert S^- g \rVert^2 = 2 (S_{\max} - m) \lVert g \rVert^2 \ge 0$, so
$S_{\max} - m \ge 0$, and the Casimir eigenvalue is
$(S_{\max} - m)(S_{\max} - m + 1)$. If $f$ had definite spin $S \ge 0$, then
necessarily $S = S_{\max} - m$; for a general ground state this constructs a
minimizing nonnegative spin sector.

Conversely, fix two distinct empty sites $p = \lbrace x, y \rbrace$. Whenever
$2 m + 2 \le V$, select $m$ disjoint pairs from $\Lambda \setminus p$ and
insert a singlet difference $(\downarrow\text{ at first site}) - (\downarrow\text{ at second site})$
on each pair. Raising cancels on each pair and an explicit configuration
witnesses nonvanishing. [Singlets](../FiniteU/Singlets.lean) and
[Sectors](../FiniteU/Sectors.lean) prove that the nonnegative spins with
nonempty sector are precisely $S_{\max} - m$ for $m \in \mathbb N$ with
$2 m + 2 \le V$, both at finite $u$ and at $u = \infty$.

Lean defines `ES L u S` for every real $S \in \mathbb R$. On an empty sector,
`Real.sInf ∅ = 0`; since $E_0 < -4 < 0$ from the spiral bound below, no empty
sector can minimize $E_0$, and its lower bound follows from $w \le 4$ and
$X \ge 0$. Because $L \ge 4$, the hypothesis $S_{\max} - S \le \delta V$ forces
$S > 0$, while any negative root $-S_0 - 1 < 0$ of $S_0 (S_0 + 1)$
automatically satisfies $S_{\max} - (-S_0 - 1) > S_{\max} > \delta V$.

## 2. Transferring the projected estimates

Let $P$ project onto $D = 0$ within the fixed-charge space. Every legal
projected configuration has the form $A = b \cup \lbrace x, y \rbrace$,
$B = b$ with $x \ne y$ and $x, y \notin b$. Define

$$
(\mathcal R f)(x, y, b) = (-1)^{[\mathrm{rank}(y) < \mathrm{rank}(x)]}\, f(b \cup \lbrace x, y \rbrace, b)
$$

on legal triples and $0$ elsewhere. Each projected configuration appears twice,
once for each ordering of $(x, y)$. The
[isometry calculation](../FiniteU/Isometry.lean) proves
$\lVert \mathcal R f \rVert^2 = 2 \lVert f \rVert^2$ on $P$, with image all
legal antisymmetric waves. For both an up hop and a down hop into $x$ from a
neighbor $z$, multiplying the electronic sign by the initial orientation gives
minus the final orientation for $(z, y)$. The
[string-parity calculation](../FiniteU/Strings.lean) accounts for any
intervening second hole, and [Intertwine](../FiniteU/Intertwine.lean) proves
$\mathcal R H_\infty = H_{\mathrm{ord}} \mathcal R$. The normalized map
$\mathcal R / \sqrt{2}$ also intertwines $H_\infty$ with the site-ordered
`Nagaoka.electronH` for every site ordering via
[Electronic](../FiniteU/Electronic.lean).

**Projected inputs compiled from `Nagaoka/`.** Write $M = \lVert g \rVert^2$
and $K = \langle g, (H_{\mathrm{ord}} + 8) g \rangle$. The included `Nagaoka/`
library supplies three estimates:

* [Dirichlet](../Nagaoka/Dirichlet.lean) and
  [Saturation](../Nagaoka/Saturation.lean) give $K \ge 0$ in general and
  $K \ge w M$ at $m = 0$, attained by the antisymmetric Slater determinant of
  the constant and first Fourier modes. For finite $u$, any vector with $m = 0$
  automatically has $D = 0$; combining this with highest-weight reduction on a
  minimizer at $S_{\max}$ proves $E_F = -8 + w$.
* [Pauli](../Nagaoka/Pauli.lean) proves
  $w M \le (1 + a) K + (1 + a^{-1}) \eta (4 w M + 2 K)$ for all
  $32 \le R \le L$ and $a > 0$, with
  $\eta = 10^{40} / R + 4 \cdot 10^{10} R^2 m / L^2$.
  [Dilute](../Nagaoka/Dilute.lean) and [Drop](../Nagaoka/Drop.lean) choose
  $a = 1/512$ and $R = 10^{50}$ to obtain $K \ge (255/256) w M$ whenever
  $L \ge 10^{50}$ and $m \le \delta V$. For $4 \le L < 10^{50}$ we have
  $\delta V < 1$, so the only nonnegative integer satisfying $m \le \delta V$
  is $m = 0$, where $K \ge w M \ge (255/256) w M$ holds directly. Crucially,
  this bound applies to every projected wave of weight $m$, including
  $\mathcal R P f$ even if $P f = 0$.
* [Spiral](../Nagaoka/Spiral.lean) and [Gain](../Nagaoka/Gain.lean) construct
  a planar spin-spiral wave and subtract $1/16$ of its residual at $E_F$,
  producing a nonzero wave with $K \le (127/128) w M$. Its electronic lift has
  $D = 0$ and therefore the same expectation at every $u \in [0, \infty]$.

[Polarized](../FiniteU/Polarized.lean) executes these transfers, yielding in
particular

$$
E_0 + 8 \le \frac{127}{128} w. \tag{1}
$$

## 3. Finite repulsion with the projected block kept intact

Fix finite $0 \le u < \infty$ and a physical state $f$ of fixed down-spin count
$|B| = m$ (with no eigenvector or highest-weight assumption). For each
configuration $c$, write $d = D(c)$, $h = 1_{d > 0}$, and choose $q > 0$.
Assign to every allowed directed hop $c \to c'$ a nonnegative charge depending
on $\Delta D = D(c') - D(c)$:

| $\Delta D$ | $+1$ | $0$ | $-1$ |
| --- | --- | --- | --- |
| Charge | $q$ | $h$ | $q^{-1}$ |

Edges inside the projected block ($D(c) = D(c') = 0$) carry zero charge; every
other reversed edge pair carries reciprocal positive charges. Pairing an up
vacancy moving from $x$ to $y$ with a down electron moving from $y$ to $x$,
checking all sixteen two-site occupation patterns in
[Degree](../FiniteU/Degree.lean) bounds the sum of the two charges by

$$
h (1_{x \text{ empty}} + 1_{y \text{ double}}) + q (1_{x \in B} + 1_{y \in B}) + 2 q^{-1} 1_{y \text{ double}}.
$$

Summing over all sites and the four nearest-neighbor directions, using $d + 2$
empty sites and $d$ doubly occupied sites, bounds the total outgoing charge
from $c$ by

$$
R_q(c) \le h (8 + 8 d) + 8 q m + 8 q^{-1} d.
$$

For each edge of positive charge $p$ with exact fermionic hopping amplitude $b$
and initial amplitude $a$, the elementary completion of squares in
[Schur](../FiniteU/Schur.lean) gives

$$
2\,\mathrm{Re}(b \bar a) + p |a|^2 + p^{-1} |b|^2 = p^{-1} |b + p a|^2 \ge 0.
$$

Reversing a hop is an involution on configurations. Summing these paired
inequalities over all bonds while leaving the projected block untouched yields

$$
\langle f, T f \rangle \ge \langle P f, T P f \rangle - \sum_c R_q(c) |f(c)|^2.
$$

Suppose now that $\langle P f, (H_\infty + 8) P f \rangle \ge k \lVert P f \rVert^2$
with $k \le 4$. Because $1 - 1_{D = 0} = h$ accounts for the missing norm
$\lVert f \rVert^2 - \lVert P f \rVert^2$, it suffices to verify pointwise that

$$
R_q(c) + (k - 8) h \le u d + \frac{512 m}{1 + u}.
$$

Since $k \le 4$ and $h \le \min(1, d)$, we have
$h (8 + 8 d) + (k - 8) h \le 12 d$. For $u < 17$, set $q = 1$: using $d \le m$,
the left-hand side is at most $20 d + 8 m \le 28 m \le 512 m / (1 + u)$. For
$u \ge 17$, set $q = 32 / (1 + u)$: then $12 d + 8 q^{-1} d = (49 + u) d / 4 \le u d$
and $8 q m = 256 m / (1 + u) \le 512 m / (1 + u)$.

[Lower](../FiniteU/Lower.lean) concludes that for every physical state $f$ with
$|B| = m$ and $0 \le u < \infty$,

$$
\langle f, (H_u + 8) f \rangle \ge \left(k - \frac{512 m}{1 + u}\right) \lVert f \rVert^2. \tag{2}
$$

Applying (2) with $k = 0$ to a highest-weight ground state (where
$m \le S_{\max} \le V / 2$) gives the global lower bound
$E_0 + 8 \ge -256 X$. Applying (2) with $k = (255/256) w$ for
$m \le \delta V$, [Envelope](../FiniteU/Envelope.lean) obtains

$$
E_S + 8 \ge \frac{255}{256} w - 512 \delta X
\qquad (S_{\max} - S \le \delta V). \tag{3}
$$

At $u = \infty$, $X = 0$ and the projected bounds give (3) directly. No Pauli
exclusion estimate is ever needed in the $D > 0$ sector.

## 4. A second variational bound

Take even $L \ge 8$, finite $u \ge 0$, $a = \lfloor L/4 \rfloor + 1$, and
$\theta = \pi / a$. [Geometry](../FiniteU/Geometry.lean) and
[Labels](../FiniteU/Labels.lean) partition $\Lambda$ into two vertical strips
$0 \le x_1 < a$ and $a \le x_1 < 2 a$, together with
$M_d = (L - 2 a) L / 2 \ge V / 8$ disjoint vertical dimers
$\lbrace (x_1, 2 j), (x_1, 2 j + 1) \rbrace$ covering the remaining columns
$2 a \le x_1 < L$.

* Each strip contains no down electron and one up vacancy, with orbital
  amplitude $\sin(\theta s)$ at horizontal offset $s \in \lbrace 0, \dots, a - 1 \rbrace$.
  The initial column $s = 0$ is a node of the vacancy orbital (so its up
  electrons remain frozen and separate adjacent regions).
* Each vertical dimer carries a fixed down electron at its odd site
  $(x_1, 2 j + 1)$ and one up vacancy distributed across the dimer with
  amplitude $1$ at the odd site (physical state $(\uparrow, \downarrow)$, zero
  doublon) and $-r$ at the even site (physical state $(0, \uparrow\downarrow)$,
  one doublon), where $r = (\sqrt{u^2 + 4} - u) / 2$ satisfies
  $(u + r) r = 1$, $0 < r \le 1$, and $r \ge 1 / (1 + u)$.
* The trial wavefunction $\psi(c)$ is the product of these single-region
  amplitudes over the up vacancies $x \in A(c)$ on configurations satisfying
  [Support](../FiniteU/Support.lean), and $0$ otherwise. Since
  $|B| = M_d$ and $|A| = M_d + 2$, every supported configuration lies in the
  two-hole sector $N_e = V - 2$.

Any down-electron hop leaves the fixed down-spin set and exits the support; any
up-vacancy hop across distinct regions breaks the single-vacancy-per-region
constraint and also exits the support. Hence all inter-region and down-spin
hops contribute zero to the Rayleigh expectation. For two sites in the same
region, every site strictly between them in site rank also lies in that region
and has even excitation parity; the CAR string calculation in
[Support](../FiniteU/Support.lean) yields hopping sign $-1$ inside each strip
and $+1$ inside each vertical dimer.

The strip recurrence (including both vertical nearest-neighbor hops) gives
$\epsilon_{\mathrm{strip}} = -(2 + 2 \cos \theta)$. On each dimer, the
contributing $2 \times 2$ block in the ordered basis
$(\uparrow, \downarrow), (0, \uparrow\downarrow)$ acts by

$$
\begin{pmatrix} 0 & 1 \\ 1 & u \end{pmatrix} \binom{1}{-r} = -r \binom{1}{-r}.
$$

Fixing the down electron suffices to obtain an extensive energy gain of $-r$
per dimer; no claim is made that this two-component subspace minimizes the full
two-site Hubbard problem.

[Orbitals](../FiniteU/Orbitals.lean), [Product](../FiniteU/Product.lean), and
[TrialEnergy](../FiniteU/TrialEnergy.lean) prove that at every configuration
$c$ with $\psi(c) \ne 0$,

$$
(H_u \psi)(c) = (2 \epsilon_{\mathrm{strip}} - r M_d) \psi(c).
$$

This support-restricted eigenvalue identity suffices to evaluate the Rayleigh
quotient exactly (no eigenvector equation is asserted outside the support).
Choosing offset $s = 1$ in each strip and the odd site in every dimer witnesses
$\psi \ne 0$.

Writing $t_0 = \pi / L \le 1$, we have $\theta \le 4 t_0$,
$\sin t_0 \ge 5 t_0 / 6$, and

$$
2 \epsilon_{\mathrm{strip}} + 8 = 4 (1 - \cos \theta) \le 2 \theta^2 \le 32 t_0^2 \le 12 w.
$$

Using $r M_d \ge (1 / (1 + u)) (V / 8) = X / 8$ yields

$$
E_0 + 8 \le 12 w - X / 8. \tag{4}
$$

For $L \in \lbrace 4, 6 \rbrace$, we have $X \le L^2 \le 36$ and
$w L^2 \ge 16$, whence $X \le 81 w$ and (1) already implies (4). At $u = \infty$,
$X = 0$ and (1) again implies (4).

## 5. Uniform separation

Taking the convex combination of (1) and (4) with fixed weights $3999/4000$ and
$1/4000$ gives

$$
E_0 + 8 \le \frac{509409}{512000} w - \frac{1}{32000} X.
$$

Subtracting this from the high-spin lower bound (3) yields the uniform gap

$$
\frac{591}{512000} w + \left(\frac{1}{32000} - 512 \delta\right) X
\ge \frac{w + X}{32768} > 0,
$$

uniformly across all even $L \ge 4$ and all $u \in [0, \infty]$.
[Gap](../FiniteU/Gap.lean) applies this margin to sector minima, to arbitrary
physical vectors of high spin or low down-spin count, and to every nonzero
ground eigenstate of definite spin or fixed magnetic weight. Setting
$S = S_{\max}$ establishes the lower bound on $E_F - E_0$, while
$E_F + 8 = w$ and $E_0 + 8 \ge -256 X$ supply the matching upper bound
$E_F - E_0 \le w + 256 X$.

**Scaling crossover and limits.** Because $16 \le w L^2 \le 64$, the two terms
$w \asymp L^{-2}$ and $X = L^2 / (1 + u)$ become comparable when
$1 + u \asymp L^4$. This reflects the crossover between the two variational
mechanisms (spiral kinetic relief vs. local superexchange dimerization) rather
than a proved phase transition. The separation controls the specified high-spin
sectors at fixed $N_e = L^2 - 2$; the unconstrained first excitation gap,
possible singlet ground states, binding across particle numbers, positive hole
densities, and finite-temperature order remain outside the theorem.

## Provenance

All proof dependencies are contained within this standalone repository and its
pinned Lean / Mathlib dependencies; no external paper theorem or numerical
input is assumed as an axiom.

* [Kou Misaki, *Macroscopic Spin Reduction from Two Holes in the Infinite-U Hubbard Model on the Square Torus*](https://github.com/takkyu2/nagaoka-two-holes-lean/tree/9eece8513aefb6923fd75844b3d1456f997b5cc7)
  ([Zenodo](https://doi.org/10.5281/zenodo.25562090), Apache-2.0). The fifty
  [`Nagaoka/`](../Nagaoka/) modules are included verbatim from that revision
  and recompiled here, and [`scripts/Interface.lean`](../scripts/Interface.lean)
  is adapted from its local declaration audit script. Neither `Challenge.lean`
  nor `Solution.lean` from that repository is imported.
* All finite-repulsion, full-Fock-space electronic, spin-sector, weighted-edge,
  dimer-trial, and uniform-separation proofs are newly developed in the thirty
  [`FiniteU/`](../FiniteU/) modules, [`Challenge.lean`](../Challenge.lean), and
  [`Solution.lean`](../Solution.lean).
