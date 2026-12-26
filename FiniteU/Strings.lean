module

public import FiniteU.Isometry

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def parity (c : Cfg L) (z : Site L) : ℂ :=
  (if z ∈ A c then -1 else 1) * (if z ∈ B c then -1 else 1)

def lead (c : Cfg L) (t : Site L) : ℂ :=
  ∏ z, if rank z < rank t then parity c z else 1

variable {x y z : Site L} {b : Finset (Site L)} {c : Cfg L}

theorem sign_product (i : Mode L) (c : Cfg L) :
    sign i c = ∏ j, if j ∈ c ∧ index j < index i then (-1:ℂ) else 1 := by
  have he : univ.filter (fun j => j ∈ c ∧ index j < index i) =
      c.filter (fun j => index j < index i) := by ext; simp
  rw [← prod_filter,he,prod_const,sign]

omit [NeZero L] in
theorem small_bit (x z : Site L) (s : Bool) :
    index (z,s) < index (x,false) ↔ rank z < rank x := by
  cases s <;> simp [index]; omega

theorem sign_first (x : Site L) (c : Cfg L) : sign (x,false) c = lead c x := by
  rw [sign_product,Fintype.prod_prod_type]
  refine prod_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool]
  by_cases h : rank z < rank x <;> simp [small_bit,h,parity]

theorem before_up (x : Site L) (i : Mode L) :
    index i < index (x,true) ↔ index i < index (x,false) ∨ i = (x,false) := by
  have h := index_inj.eq_iff (a:=i) (b:=(x,false))
  rw [← h]
  simp only [index, Bool.toNat_true, Bool.toNat_false]
  omega

theorem sign_second (x : Site L) (c : Cfg L) :
    sign (x,true) c = lead c x * (if x ∈ B c then -1 else 1) := by
  rw [← sign_first]
  have he : c.filter (fun i => index i < index (x,true)) =
      if (x,false) ∈ c then insert (x,false) (c.filter (fun i => index i < index (x,false)))
      else c.filter (fun i => index i < index (x,false)) := by
    ext i
    by_cases hi : i = (x,false)
    · subst i
      split <;> simp [before_up, *]
    · split <;> simp [before_up,hi]
  unfold sign
  rw [he]
  by_cases h : (x,false) ∈ c
  · simp only [h,ite_true,mem_B]
    rw [card_insert_of_notMem (by simp),pow_succ]
  · simp [h]

omit [NeZero L] in
theorem coeff_form (s : Bool) (x y : Site L) (c : Cfg L) :
    coeff s x y c =
      (if s then -1 else 1) * sign (x,s) c * sign (y,s) c * orient y x := by
  have h : index (x,s) < index (y,s) ↔ rank x < rank y := by
    simp [index]
  simp only [coeff,sign_toggle,h,orient]
  split_ifs <;> ring

theorem parity_eq (h : x ∈ A c ↔ x ∈ B c) : parity c x = 1 := by
  unfold parity
  simp only [h]
  split <;> simp

@[simp] theorem parity_sq (c : Cfg L) (x : Site L) : parity c x * parity c x = 1 := by
  unfold parity
  split_ifs <;> norm_num

/-- If the open interval between two modes has even site parity everywhere,
only its left endpoint contributes. This includes every adjacent dimer. -/
theorem lead_cross (h : rank x < rank y)
    (hi : ∀ z, rank x < rank z → rank z < rank y → (z ∈ A c ↔ z ∈ B c)) :
    lead c x * lead c y = parity c x := by
  unfold lead
  rw [← prod_mul_distrib]
  refine (prod_eq_single x ?_ (fun hn => False.elim (hn (mem_univ x)))).trans ?_
  case refine_2 => simp [h]
  intro z _ hz
  rcases lt_or_gt_of_ne (rank_inj.ne hz) with h'|h'
  · simp [h',h'.trans h]
  by_cases hy : rank z < rank y
  · simp [hy,not_lt_of_ge h'.le,parity_eq (hi z h' hy)]
  · simp [hy,not_lt_of_ge h'.le]

theorem lead_pack (h : Nagaoka.Legal x y b) (t : Site L) :
    lead (pack x y b) t = orient t x * orient t y := by
  have he (z : Site L) :
      (if rank z < rank t then parity (pack x y b) z else 1) =
      (if z = x then orient t x else 1) * (if z = y then orient t y else 1) := by
    by_cases hx : z = x
    · subst z
      simp only [parity,A_pack,B_pack,mem_insert,h.1,h.2.1,orient]
      split_ifs <;> simp_all
    by_cases hy : z = y
    · subst z
      simp only [parity,A_pack,B_pack,mem_insert,h.2.2,hx,orient]
      split_ifs <;> simp_all
    have hp : z ∈ A (pack x y b) ↔ z ∈ B (pack x y b) := by
      simp only [A_pack,B_pack,mem_insert,hx,hy,false_or]
    simp [hx,hy,parity_eq hp]
  simp only [lead,he,prod_mul_distrib]
  simp

theorem coeff_hole_up (h : Nagaoka.Legal x y b) (hz : z ∉ b) :
    orient x y * coeff true x z (pack x y b) = -orient z y := by
  rw [coeff_form,sign_second,sign_second,lead_pack h,lead_pack h,B_pack,
    ite_eq_right h.2.1,ite_eq_right hz]
  have hs : orient x x = 1 := by simp [orient]
  rw [hs,ite_eq_left (rfl : true = true)]
  linear_combination (-orient z y * orient z x ^ 2) * (orient_sq x y) -
    orient z y * (orient_sq z x)

theorem coeff_hole_down (h : Nagaoka.Legal x y b) (hz : z ∈ b) :
    orient x y * coeff false z x (pack x y b) = -orient z y := by
  have hx : x ≠ z := fun e => h.2.1 (e.symm ▸ hz)
  rw [coeff_form,sign_first,sign_first,lead_pack h,lead_pack h,orient_flip hx.symm,ite_eq_right (by decide : ¬ false = true),
    show orient x x = 1 by simp [orient]]
  linear_combination (-orient z y * orient z x ^ 2) * (orient_sq x y) -
    orient z y * (orient_sq z x)

end Hubbard
