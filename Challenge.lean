module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-! The full electronic Fock space. The reference vector has one up electron
per site. A bit in channel true removes an up electron, a bit in channel
false adds a down electron. The local order is down, up vacancy. -/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

abbrev Site (L : ℕ) := ZMod L × ZMod L
abbrev Mode (L : ℕ) := Site L × Bool
abbrev Cfg (L : ℕ) := Finset (Mode L)
abbrev Ket (L : ℕ) := Cfg L → ℂ
abbrev Op (L : ℕ) := Module.End ℂ (Ket L)

variable {L : ℕ} [NeZero L]

def rank (x : Site L) : ℕ := x.1.val * L + x.2.val
def index (i : Mode L) : ℕ := 2 * rank i.1 + i.2.toNat

def sites (c : Cfg L) (s : Bool) : Finset (Site L) := univ.filter fun x => (x,s) ∈ c
def A (c : Cfg L) := sites c true
def B (c : Cfg L) := sites c false
def D (c : Cfg L) : ℕ := (B c \ A c).card

def toggle (i : Mode L) (c : Cfg L) : Cfg L := if i ∈ c then c.erase i else insert i c
def sign (i : Mode L) (c : Cfg L) : ℂ := (-1) ^ (c.filter fun j => index j < index i).card

/-- Creation (p = true) or annihilation of a reference-vacuum excitation. -/
def bit (i : Mode L) (p : Bool) : Op L where
  toFun f c := if decide (i ∈ c) = p then sign i c * f (toggle i c) else 0
  map_add' f g := by ext c : 1; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' r f := by ext c : 1; simp only [Pi.smul_apply, RingHom.id_apply]
                      split <;> simp [mul_left_comm]

/-- Physical electron operators in the same basis. -/
def create (i : Mode L) : Op L := bit i (!i.2)
def destroy (i : Mode L) : Op L := bit i i.2

def diag (w : Cfg L → ℝ) : Op L where
  toFun f c := w c • f c
  map_add' f g := by ext c : 1; simp [smul_add]
  map_smul' r f := by ext c : 1; simp [Complex.real_smul, mul_left_comm]

def right : Site L := (1,0)
def up : Site L := (0,1)
def shifts : Finset (Site L) := {right,-right,up,-up}

def hop (x y : Site L) (s : Bool) : Op L := create (x,s) * destroy (y,s)

/-- Bare electron hopping +1 along each directed nearest-neighbor bond. -/
def T (L : ℕ) [NeZero L] : Op L :=
  ∑ a ∈ shifts, ∑ x, (hop x (x+a) true + hop x (x+a) false)

/-- none is the hard constraint at infinity. For some u all configurations
in the Nₑ = V − 2 sector are retained, including every doublon count. -/
def Valid (u : Option ℝ) (c : Cfg L) : Prop :=
  (A c).card = (B c).card + 2 ∧ (u = none → D c = 0)

instance (u : Option ℝ) (c : Cfg L) : Decidable (Valid u c) := by
  classical
  unfold Valid
  infer_instance

def cut (L : ℕ) [NeZero L] (u : Option ℝ) : Op L :=
  diag fun c => if Valid u c then 1 else 0

def H (L : ℕ) [NeZero L] (u : Option ℝ) : Op L :=
  cut L u * (T L + diag (fun c => u.getD 0 * D c)) * cut L u

def raise (L : ℕ) [NeZero L] : Op L := ∑ x, create (x,true) * destroy (x,false)
def lower (L : ℕ) [NeZero L] : Op L := ∑ x, create (x,false) * destroy (x,true)
def sMax (L : ℕ) : ℝ := ((L:ℝ)^2 - 2) / 2
def Sz (L : ℕ) [NeZero L] : Op L := diag fun c => sMax L - (B c).card
def casimir (L : ℕ) [NeZero L] : Op L :=
  lower L * raise L + Sz L * (Sz L + 1)

def Physical (u : Option ℝ) (f : Ket L) : Prop := ∀ c, ¬ Valid u c → f c = 0
def Weight (m : ℕ) (f : Ket L) : Prop := ∀ c, (B c).card ≠ m → f c = 0
def Spin (S : ℝ) (f : Ket L) : Prop := casimir L f = (S * (S+1)) • f
def pair (f g : Ket L) : ℝ := ∑ c, (f c * conj (g c)).re
def mass (f : Ket L) : ℝ := ∑ c, normSq (f c)
def energy (u : Option ℝ) (f : Ket L) : ℝ := pair (H L u f) f

def units (L : ℕ) [NeZero L] (u : Option ℝ) : Set (Ket L) := {f | Physical u f ∧ mass f = 1}
def sector (L : ℕ) [NeZero L] (u : Option ℝ) (S : ℝ) : Set (Ket L) :=
  {f | f ∈ units L u ∧ Spin S f}
def E₀ (L : ℕ) [NeZero L] (u : Option ℝ) : ℝ := sInf (energy u '' units L u)
def ES (L : ℕ) [NeZero L] (u : Option ℝ) (S : ℝ) : ℝ := sInf (energy u '' sector L u S)
def EF (L : ℕ) [NeZero L] (u : Option ℝ) := ES L u (sMax L)
def w (L : ℕ) : ℝ := 4 * Real.sin (Real.pi / L)^2
def X (L : ℕ) (u : Option ℝ) : ℝ :=
  match u with
  | none => 0
  | some v => (L:ℝ)^2 / (1+v)

/-- The full occupation matrices, independent of the constraint. -/
def n (s : Bool) (x : Site L) : Op L := create (x,s) * destroy (x,s)
def number (L : ℕ) [NeZero L] : Op L := ∑ x, (n true x + n false x)
def interaction (L : ℕ) [NeZero L] : Op L := ∑ x, n true x * n false x

def block (i : ℕ) (f : Ket L) : Ket L :=
  diag (fun c => if (B c).card = i then 1 else 0) f

/-- The staggered phase in the reference-vacuum basis. -/
def color (x : Site L) : ℝ := (-1)^(x.1.val + x.2.val)
def shade (c : Cfg L) : ℝ := ∏ i ∈ c, color i.1
def gauge (L : ℕ) : Op L := diag shade

def Hminus (L : ℕ) [NeZero L] (u : Option ℝ) : Op L :=
  cut L u * (-T L + diag (fun c => u.getD 0 * D c)) * cut L u

/-- The entire spin-orbital Fock basis, adjunction and all three CAR. -/
theorem canonical_electrons (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    Fintype.card (Site L) = L^2 ∧ Fintype.card (Cfg L) = 2^(L^2 * 2) ∧
    (shifts (L:=L)).card = 4 ∧ (0 : Site L) ∉ shifts ∧
    (∀ i : Mode L, ∀ f g, pair (destroy i f) g = pair f (create i g)) ∧
    ∀ i j : Mode L,
      create i * create j + create j * create i = 0 ∧
      destroy i * destroy j + destroy j * destroy i = 0 ∧
      destroy i * create j + create j * destroy i = if i = j then 1 else 0 := by
  sorry

/-- Only particle number is restricted at finite u. At infinity the
additional constraint is the kernel of the on-site repulsion. -/
theorem electronic_model (L : ℕ) [NeZero L] (u : Option ℝ) :
    (∀ f : Ket L, Physical u f ↔ number L f = ((L:ℝ)^2-2) • f ∧
      (u = none → interaction L f = 0)) ∧
    interaction L = diag (fun c => (D c:ℝ)) ∧
    (∀ f : Ket L, Physical u f →
      (2:ℝ) • Sz L f = (∑ x, (n true x - n false x)) f) ∧
    cut L none * H L u * cut L none = H L none := by
  sorry

/-- Exact staggered equivalence to the conventional negative hopping. -/
theorem staggered_sign (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L) (u : Option ℝ) :
    casimir L * gauge L = gauge L * casimir L ∧
    ∀ f : Ket L, gauge L (gauge L f) = f ∧ mass (gauge L f) = mass f ∧
      (Physical u f → Physical u (gauge L f)) ∧
      H L u (gauge L f) = gauge L (Hminus L u f) := by
  sorry

/-- Energy and spin are compatible throughout the Fock space. -/
theorem spin_symmetry (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ) :
    (∀ f g, pair (H L u f) g = pair f (H L u g)) ∧
    (∀ f g, pair (raise L f) g = pair f (lower L g)) ∧
    raise L * H L u = H L u * raise L ∧ lower L * H L u = H L u * lower L ∧
    casimir L * H L u = H L u * casimir L := by
  sorry

/-- Attainment, exact set of physical total spins and existence of a
minimizing spin sector. The same statements include the projected endpoint. -/
theorem finite_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ) :
    (∃ f ∈ units L u, H L u f = E₀ L u • f) ∧
    (∀ S, 0 ≤ S → ((sector L u S).Nonempty ↔
      ∃ m : ℕ, 2*m+2 ≤ L^2 ∧ S = sMax L - m)) ∧
    (∀ S, (sector L u S).Nonempty → ∃ f ∈ sector L u S, H L u f = ES L u S • f) ∧
    ∃ S, 0 ≤ S ∧ (sector L u S).Nonempty ∧ ES L u S = E₀ L u := by
  sorry

/-- Select a magnetic component of the supplied eigenstate and raise it. -/
theorem highest_weight (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ)
    (f : Ket L) (e : ℝ) (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f) :
    ∃ i j m : ℕ, j+m = i ∧
      let g := (raise L)^[j] (block i f)
      Physical u g ∧ g ≠ 0 ∧ H L u g = e • g ∧ Weight m g ∧ raise L g = 0 ∧
        0 ≤ sMax L - m ∧ Spin (sMax L - m) g ∧
        ∀ S, 0 ≤ S → Spin S f → S = sMax L - m := by
  sorry

/-- Finite-u form estimates, with no eigenvector or highest-weight hypothesis. -/
theorem finite_repulsion (L : ℕ) [NeZero L] (hL : 4 ≤ L) (v : ℝ) (hv : 0 ≤ v)
    (m : ℕ) (f : Ket L) (hp : Physical (some v) f) (hw : Weight m f) :
    -(512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f ∧
    ((m:ℝ) ≤ 1/10^120 * (L:ℝ)^2 →
      ((1-1/256)*w L - 512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f) := by
  sorry

/-- The fully polarized energy and two competing variational upper bounds. -/
theorem energy_bounds (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) :
    EF L u + 8 = w L ∧ -256 * X L u ≤ E₀ L u + 8 ∧
    E₀ L u + 8 ≤ (1 - 1/128) * w L ∧
    E₀ L u + 8 ≤ 12 * w L - X L u / 8 := by
  sorry

/-- Exclusion holds for arbitrary vectors of a given weight or total spin. -/
theorem exclusion (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) (f : Ket L) (hp : Physical u f) :
    (∀ m : ℕ, Weight m f → (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2 →
      (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f) ∧
    (∀ S : ℝ, Spin S f → sMax L - S ≤ 1/10^120 * (L:ℝ)^2 →
      (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f) := by
  sorry

/-- Every ground vector of definite spin or magnetic weight. -/
theorem ground_vectors (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) (f : Ket L)
    (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = E₀ L u • f) :
    (∀ S, Spin S f → 1/10^120 * (L:ℝ)^2 < sMax L - S) ∧
    (∀ m, Weight m f → 1/10^120 * (L:ℝ)^2 < (m:ℝ)) := by
  sorry

/-- Uniform in the box, the repulsion (including zero and infinity), and
the choice of multiplet. Energies are total energies in hopping units. -/
theorem macroscopic_spin_drop (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) :
    EF L u + 8 = w L ∧
    0 < (w L + X L u)/32768 ∧
    (w L + X L u)/32768 ≤ EF L u - E₀ L u ∧ EF L u - E₀ L u ≤ w L + 256*X L u ∧
    (∀ S : ℝ, sMax L - S ≤ 1/10^120 * (L:ℝ)^2 →
      (w L + X L u)/32768 ≤ ES L u S - E₀ L u) ∧
    (∃ S : ℝ, 0 ≤ S ∧ (sector L u S).Nonempty ∧ ES L u S = E₀ L u) ∧
    ∀ S : ℝ, ES L u S = E₀ L u → 1/10^120 * (L:ℝ)^2 < sMax L - S := by
  sorry

end Hubbard
