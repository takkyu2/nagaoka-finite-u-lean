module

public import FiniteU.Envelope

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

/-- One nodal column at the beginning of each strip. Their positive
width is floor(L/4). All other columns are split into vertical pairs. -/
def width (L : ℕ) : ℕ := L/4 + 1
def strip (x : Site L) : Prop := x.1.val < 2 * width L
instance (x : Site L) : Decidable (strip x) := by unfold strip; infer_instance
def offset (x : Site L) : ℕ := if x.1.val < width L then 0 else width L

abbrev Label := Bool ⊕ (ℕ × ℕ)
def tag (x : Site L) : Label :=
  if x.1.val < width L then .inl false else
    if x.1.val < 2 * width L then .inl true else .inr (x.1.val,x.2.val / 2)

def fixed (L : ℕ) [NeZero L] : Finset (Site L) :=
  univ.filter fun z => ¬ strip z ∧ z.2.val % 2 = 1

@[simp] theorem mem_fixed {x : Site L} :
    x ∈ fixed L ↔ ¬ strip x ∧ x.2.val % 2 = 1 := by simp [fixed]

section
omit [NeZero L]

variable {x y : Site L}

theorem in_strip (h : strip x) :
    offset x ≤ x.1.val ∧ x.1.val < offset x + width L := by
  unfold strip at h
  unfold offset
  split <;> omega

theorem strip_tag (h : strip x) (y : Site L) :
    tag y = tag x ↔ offset x ≤ y.1.val ∧ y.1.val < offset x + width L := by
  unfold strip at h
  unfold tag offset
  split_ifs <;> simp <;> omega

theorem dimer_tag (h : ¬ strip x) (y : Site L) :
    tag y = tag x ↔ y.1.val = x.1.val ∧ y.2.val / 2 = x.2.val / 2 := by
  unfold strip at h
  unfold tag
  split_ifs <;> simp <;> omega

theorem same_strip (h : tag x = tag y) : strip x ↔ strip y := by
  unfold tag at h
  unfold strip
  split_ifs at h <;> simp_all; omega

theorem same_offset (hx : strip x) (h : tag x = tag y) : offset x = offset y := by
  have hy := (strip_tag hx y).mp h.symm
  unfold offset at *
  split_ifs at * <;> omega

end

variable {x y z : Site L}

theorem rank_mono (h : rank x < rank y) : x.1.val ≤ y.1.val :=
  le_of_not_gt fun he => h.not_gt (rank_strict he)

theorem between (he : tag x = tag y) (h : rank x < rank z) (k : rank z < rank y) :
    tag z = tag x := by
  have h₁ := rank_mono h
  have h₂ := rank_mono k
  by_cases hx : strip x
  · have hy := (strip_tag hx y).mp he.symm
    have hu := in_strip hx
    rw [strip_tag hx]
    omega
  · obtain ⟨ha,hb⟩ := (dimer_tag hx y).mp he.symm
    have hz : z.1.val = x.1.val := by omega
    unfold rank at h k
    rw [hz] at h k
    rw [ha] at k
    omega

omit [NeZero L] in
theorem dimer_tight (hx : ¬ strip x) (h : tag x = tag y) (hxy : rank x < rank y) :
    x.2.val % 2 = 0 ∧ y.2.val % 2 = 1 := by
  obtain ⟨h₁,h₂⟩ := (dimer_tag hx y).mp h.symm
  unfold rank at hxy
  rw [h₁] at hxy
  omega

omit [NeZero L] in
theorem plus_one {a : ZMod L} (h : a.val + 1 < L) : (a+1).val = a.val + 1 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact h),ZMod.val_one]

theorem minus_one {a : ZMod L} (h : 0 < a.val) : (a + -1).val + 1 = a.val := by
  let b : ZMod L := ↑(a.val - 1)
  have hb : b.val = a.val - 1 := ZMod.val_natCast_of_lt (by have := a.val_lt; omega)
  have he : b + 1 = a := by
    apply ZMod.val_injective L
    rw [plus_one (by have := a.val_lt; omega)]
    omega
  rw [show a + -1 = b by rw [← he,add_neg_cancel_right]]
  omega

def mateStep (x : Site L) : Site L := if x.2.val % 2 = 0 then up else -up

theorem mate_info (ev : Even L) (hx : ¬ strip x) :
    mateStep x ∈ shifts ∧ tag (x + mateStep x) = tag x ∧
      ((x + mateStep x).2.val % 2 = 1 ↔ x.2.val % 2 = 0) := by
  rw [dimer_tag hx]
  have h0 := x.2.val_lt
  have h1 := Nat.even_iff.mp ev
  unfold mateStep
  split
  · have ht := plus_one (a:=x.2) (by omega)
    simp [shifts,up,ht]
    omega
  · have ht := minus_one (a:=x.2) (by omega)
    simp only [shifts,mem_insert,mem_singleton,up,Prod.fst_add,Prod.fst_neg,neg_zero,add_zero,
      Prod.snd_add,Prod.snd_neg]
    exact ⟨by simp,⟨trivial,by omega⟩,by omega⟩

theorem mate_unique (ev : Even L) (hx : ¬ strip x) (a : Site L)
    (ha : x ≠ x+a) (he : tag (x+a) = tag x) : a = mateStep x := by
  have hu := mate_info ev hx
  obtain ⟨h₁,h₂⟩ := (dimer_tag hx (x+a)).mp he
  obtain ⟨h₃,h₄⟩ := (dimer_tag hx _).mp hu.2.1
  have ne : (x+a).2.val ≠ x.2.val := fun h =>
    ha (Prod.ext (ZMod.val_injective L h₁.symm) (ZMod.val_injective L h.symm))
  have hd := hu.2.2
  apply add_left_cancel (a:=x)
  exact Prod.ext (ZMod.val_injective L (h₁.trans h₃.symm)) (ZMod.val_injective L (by omega))

end Trial
end Hubbard
