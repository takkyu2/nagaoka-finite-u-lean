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

end Hubbard
