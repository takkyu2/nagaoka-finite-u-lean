module

public import FiniteU.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

theorem rank_strict {x y : Site L} (h : x.1.val < y.1.val) : rank x < rank y := by
  have he := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at he
  unfold rank
  have := x.2.val_lt
  omega

theorem rank_inj : Function.Injective (rank (L:=L)) := by
  intro x y h
  have hx : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with he|he|he
    · exact absurd h (rank_strict he).ne
    · exact he
    · exact absurd h.symm (rank_strict he).ne
  unfold rank at h
  rw [hx] at h
  exact Prod.ext (ZMod.val_injective L hx) (ZMod.val_injective L (Nat.add_left_cancel h))

theorem index_inj : Function.Injective (index (L:=L)) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  cases s <;> cases t <;> simp [index] at h
  all_goals first | omega | exact Prod.ext (rank_inj (show rank x = rank y by omega)) rfl

variable {i j : Mode L} {c : Cfg L}

@[simp] theorem mem_sites {s : Bool} {x : Site L} : x ∈ sites c s ↔ (x,s) ∈ c :=
  by simp [sites]

@[simp] theorem mem_A {x : Site L} : x ∈ A c ↔ (x,true) ∈ c := mem_sites
@[simp] theorem mem_B {x : Site L} : x ∈ B c ↔ (x,false) ∈ c := mem_sites

section
omit [NeZero L]

@[simp] theorem toggle_self (i : Mode L) (c : Cfg L) : i ∈ toggle i c ↔ i ∉ c := by
  by_cases h : i ∈ c <;> simp [toggle,h]

theorem toggle_other (h : i ≠ j) : i ∈ toggle j c ↔ i ∈ c := by
  unfold toggle
  split <;> simp [h]

@[simp] theorem toggle_twice (i : Mode L) (c : Cfg L) : toggle i (toggle i c) = c := by
  by_cases h : i ∈ c
  · simp [toggle,h]
  · simp [toggle,h]

theorem toggle_comm (i j : Mode L) (c : Cfg L) :
    toggle i (toggle j c) = toggle j (toggle i c) := by
  by_cases h : i = j
  · rw [h]
  ext k
  by_cases hi : k = i
  · subst k; simp [toggle_other h]
  by_cases hj : k = j
  · subst k; simp [toggle_other hi]
  rw [toggle_other hi, toggle_other hj, toggle_other hj, toggle_other hi]

def flipEquiv (i : Mode L) : Equiv.Perm (Cfg L) :=
  Function.Involutive.toPerm _ (toggle_twice i)

@[simp] theorem sign_sq (i : Mode L) (c : Cfg L) : sign i c * sign i c = 1 := by
  unfold sign
  rw [← sq,← pow_mul,mul_comm,pow_mul]
  simp

@[simp] theorem sign_conj (i : Mode L) (c : Cfg L) : conj (sign i c) = sign i c := by
  simp [sign]

@[simp] theorem sign_norm (i : Mode L) (c : Cfg L) : normSq (sign i c) = 1 := by
  simp [sign, map_pow]

theorem sign_insert (h : j ∉ c) (i : Mode L) :
    sign i (insert j c) = if index j < index i then -sign i c else sign i c := by
  unfold sign
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [h]),pow_succ,mul_neg_one]
  · rfl

theorem sign_toggle (i j : Mode L) (c : Cfg L) :
    sign i (toggle j c) = if index j < index i then -sign i c else sign i c := by
  by_cases hj : j ∈ c
  · have he := sign_insert (notMem_erase j c) i
    rw [insert_erase hj] at he
    rw [toggle,ite_eq_left hj]
    split <;> simp_all only [ite_true,ite_false,neg_neg]
  · rw [toggle, ite_eq_right hj, sign_insert hj]

@[simp] theorem sign_own (i : Mode L) (c : Cfg L) : sign i (toggle i c) = sign i c := by
  simp [sign_toggle]

theorem bit_apply (i : Mode L) (p : Bool) (f : Ket L) (c : Cfg L) :
    bit i p f c = if decide (i ∈ c) = p then sign i c * f (toggle i c) else 0 := rfl

end

theorem bit_cross (h : i ≠ j) (p q : Bool) :
    bit i p * bit j q + bit j q * bit i p = 0 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  simp only [LinearMap.add_apply,mul_apply_eq_comp,Pi.add_apply,LinearMap.zero_apply,
    Pi.zero_apply,bit_apply,toggle_other h,toggle_other h.symm,sign_toggle,
    toggle_comm j i c]
  rcases lt_or_gt_of_ne (index_inj.ne h) with hij|hij
  · simp only [hij,not_lt_of_ge hij.le,ite_true,ite_false]
    split_ifs <;> ring
  · simp only [hij,not_lt_of_ge hij.le,ite_true,ite_false]
    split_ifs <;> ring

section
omit [NeZero L]

theorem bit_square (i : Mode L) (p : Bool) : bit i p * bit i p = 0 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  cases p <;> by_cases h : i ∈ c <;> simp [bit_apply,h]

theorem bit_unit (i : Mode L) (p : Bool) :
    bit i p * bit i (!p) + bit i (!p) * bit i p = 1 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  cases p <;> by_cases h : i ∈ c <;> simp [bit_apply,h,← mul_assoc]

end

theorem car_cc (i j : Mode L) : create i * create j + create j * create i = 0 := by
  by_cases h : i = j
  · subst j; simp [create,bit_square]
  exact bit_cross h _ _

theorem car_dd (i j : Mode L) : destroy i * destroy j + destroy j * destroy i = 0 := by
  by_cases h : i = j
  · subst j; simp [destroy,bit_square]
  exact bit_cross h _ _

theorem car_dc (i j : Mode L) :
    destroy i * create j + create j * destroy i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j; rw [ite_eq_left rfl]; exact bit_unit i _
  rw [ite_eq_right h]
  exact bit_cross h _ _

end Hubbard
