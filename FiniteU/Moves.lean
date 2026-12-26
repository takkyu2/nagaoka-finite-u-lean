module

public import FiniteU.Adjoint

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def Move (s : Bool) (x y : Site L) (c : Cfg L) : Prop := (x,s) ∈ c ∧ (y,s) ∉ c

instance (s : Bool) (x y : Site L) (c : Cfg L) : Decidable (Move s x y c) := by
  unfold Move
  infer_instance

def jump (s : Bool) (x y : Site L) (c : Cfg L) := toggle (y,s) (toggle (x,s) c)
def coeff (s : Bool) (x y : Site L) (c : Cfg L) : ℂ :=
  (if s then -1 else 1) * sign (x,s) c * sign (y,s) (toggle (x,s) c)

def edge (s : Bool) (x y : Site L) : Op L :=
  let p := bit (x,s) true * bit (y,s) false
  if s then -p else p

variable {c : Cfg L} {x y : Site L} {s : Bool}

section
omit [NeZero L]

theorem Move.ne (h : Move s x y c) : x ≠ y := by
  rintro rfl
  exact h.2 h.1

theorem jump_symm (s : Bool) (x y : Site L) (c : Cfg L) :
    jump s x y c = jump s y x c := toggle_comm _ _ _

@[simp] theorem jump_back (s : Bool) (x y : Site L) (c : Cfg L) :
    jump s y x (jump s x y c) = c := by simp [jump]

def jumpEquiv (s : Bool) (x y : Site L) : Equiv.Perm (Cfg L) where
  toFun := jump s x y
  invFun := jump s y x
  left_inv := jump_back _ _ _
  right_inv := jump_back _ _ _

theorem Move.back (h : Move s x y c) : Move s y x (jump s x y c) := by
  have hx : (x,s) ≠ (y,s) := by simp [h.ne]
  rw [Move,jump,toggle_other hx,toggle_self,toggle_other hx.symm,toggle_self]
  exact ⟨h.2, not_not.mpr h.1⟩

theorem move_iff (s : Bool) (x y : Site L) (c : Cfg L) :
    Move s x y c ↔ Move s y x (jump s x y c) :=
  ⟨Move.back, fun h => by simpa only [jump_back] using h.back⟩

theorem Move.jump_eq (h : Move s x y c) : jump s x y c = insert (y,s) (c.erase (x,s)) := by
  simp [jump,toggle,h.1,h.2]

@[simp] theorem coeff_norm (s : Bool) (x y : Site L) (c : Cfg L) :
    normSq (coeff s x y c) = 1 := by cases s <;> simp [coeff]

theorem edge_apply (s : Bool) (h : x ≠ y) (f : Ket L) (c : Cfg L) :
    edge s x y f c = if Move s x y c then coeff s x y c * f (jump s x y c) else 0 := by
  have hy : (y,s) ≠ (x,s) := by simp [Ne.symm h]
  by_cases hx : (x,s) ∈ c <;> by_cases hz : (y,s) ∈ c <;>
    cases s <;> simp [edge,bit_apply,Move,coeff,jump,toggle_other hy,hx,hz,mul_assoc]

end

theorem Move.sites_eq (h : Move s x y c) :
    sites (jump s x y c) s = insert y ((sites c s).erase x) := by
  ext z
  simp [h.jump_eq]

theorem Move.other_eq (h : Move s x y c) :
    sites (jump s x y c) (!s) = sites c (!s) := by
  ext z
  cases s <;> simp [h.jump_eq]

theorem Move.card (h : Move s x y c) (t : Bool) :
    (sites (jump s x y c) t).card = (sites c t).card := by
  by_cases he : t = s
  · subst t
    rw [h.sites_eq,card_insert_of_notMem (by simp [h.2]),card_erase_add_one (mem_sites.mpr h.1)]
  have : t = !s := by cases t <;> cases s <;> simp_all
  rw [this,h.other_eq]

theorem Move.Acard (h : Move s x y c) : (A (jump s x y c)).card = (A c).card := h.card true
theorem Move.Bcard (h : Move s x y c) : (B (jump s x y c)).card = (B c).card := h.card false

theorem Move.overlap (h : Move s x y c) :
    (sites (jump s x y c) s ∩ sites (jump s x y c) (!s)).card +
      (if (x,!s) ∈ c then 1 else 0) =
    (sites c s ∩ sites c (!s)).card + (if (y,!s) ∈ c then 1 else 0) := by
  have hr (v : Finset (Site L)) : (v ∩ sites c (!s)).card =
      ∑ z ∈ v, if (z,!s) ∈ c then 1 else 0 := by
    rw [← filter_mem_eq_inter,card_filter]
    simp only [mem_sites]
  rw [h.sites_eq,h.other_eq,hr,hr,sum_insert (by simp [h.2]),
    add_assoc,sum_erase_add _ _ (mem_sites.mpr h.1),add_comm]

theorem Move.delta (h : Move s x y c) :
    D (jump s x y c) + (if (y,!s) ∈ c then 1 else 0) =
    D c + (if (x,!s) ∈ c then 1 else 0) := by
  have ha (d : Cfg L) : D d + (sites d s ∩ sites d (!s)).card = (B d).card := by
    cases s
    · exact card_sdiff_add_card_inter _ _
    · rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  have hb := ha (jump s x y c)
  rw [h.Bcard] at hb
  have hh := ha c
  have ho := h.overlap
  omega

theorem edge_eq (h : x ≠ y) : edge true x y = hop y x true := by
  have he := bit_cross (show (x,true) ≠ (y,true) by simp [h]) true false
  exact neg_eq_of_add_eq_zero_right he

theorem T_edges (hL : 4 ≤ L) :
    T L = ∑ a ∈ shifts, ∑ x, ∑ s : Bool, edge s x (x+a) := by
  unfold T
  simp only [Fintype.sum_bool,sum_add_distrib]
  apply congrArg₂ (· + ·) _ rfl
  rw [sum_reverse (fun x y : Site L => hop x y true)]
  exact sum_congr rfl fun a ha => sum_congr rfl fun x _ => (edge_eq (step_ne hL ha x)).symm

theorem T_apply (hL : 4 ≤ L) (f : Ket L) (c : Cfg L) :
    T L f c = ∑ a ∈ shifts, ∑ x, ∑ s : Bool,
      if Move s x (x+a) c then coeff s x (x+a) c * f (jump s x (x+a) c) else 0 := by
  rw [T_edges hL]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun a ha => sum_congr rfl fun x _ =>
    sum_congr rfl fun s _ => edge_apply _ (step_ne hL ha x) _ _

end Hubbard
