module

public import FiniteU.Moves

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def oneBody (i j : Mode L) : Op L := create i * destroy j

theorem normal_order (i j k l : Mode L) :
    oneBody i j * oneBody k l = (if j = k then oneBody i l else 0) -
      (create i * create k) * (destroy j * destroy l) := by
  have h := eq_sub_of_add_eq (car_dc j k)
  unfold oneBody
  rw [mul_assoc, ← mul_assoc (destroy j),h,sub_mul,mul_sub]
  split <;> simp [mul_assoc]

theorem bilinear_bracket (i j k l : Mode L) :
    oneBody i j * oneBody k l - oneBody k l * oneBody i j =
      (if j = k then oneBody i l else 0) - (if l = i then oneBody k j else 0) := by
  have ha (P Q : Op L) : (-P)*(-Q) = P*Q := by
    refine LinearMap.ext fun f => ?_
    simp
  rw [normal_order,normal_order k l,
    eq_neg_of_add_eq_zero_left (car_cc k i),eq_neg_of_add_eq_zero_left (car_dd l j),
    ha,sub_sub_sub_cancel_right]

theorem raise_eq : raise L = ∑ x, oneBody (x,true) (x,false) := rfl
theorem lower_eq : lower L = ∑ x, oneBody (x,false) (x,true) := rfl

theorem raise_hop (x y : Site L) (s : Bool) :
    raise L * hop x y s - hop x y s * raise L =
      if s then -oneBody (x,true) (y,false) else oneBody (x,true) (y,false) := by
  change raise L * oneBody (x,s) (y,s) - oneBody (x,s) (y,s) * raise L = _
  rw [raise_eq,sum_mul,mul_sum,← sum_sub_distrib]
  cases s <;> simp [bilinear_bracket]

theorem raise_T : raise L * T L = T L * raise L := by
  rw [T,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_add,add_mul,← sub_eq_zero,add_sub_add_comm,raise_hop,raise_hop]
  simp

theorem ladder_bracket :
    raise L * lower L - lower L * raise L =
      ∑ x, (oneBody (x,true) (x,true) - oneBody (x,false) (x,false)) := by
  rw [lower_eq,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [raise_eq,sum_mul,mul_sum,← sum_sub_distrib]
  simp only [bilinear_bracket,sum_sub_distrib]
  simp

theorem number_up (x : Site L) (f : Ket L) (c : Cfg L) :
    oneBody (x,true) (x,true) f c = if x ∈ A c then 0 else f c := by
  by_cases h : (x,true) ∈ c <;> simp [oneBody,create,destroy,bit_apply,h,← mul_assoc]

theorem number_dn (x : Site L) (f : Ket L) (c : Cfg L) :
    oneBody (x,false) (x,false) f c = if x ∈ B c then f c else 0 := by
  by_cases h : (x,false) ∈ c <;> simp [oneBody,create,destroy,bit_apply,h,← mul_assoc]

theorem vol (L : ℕ) [NeZero L] : Fintype.card (Site L) = L^2 := by simp [Site,sq]

theorem ladder_apply {u : Option ℝ} {f : Ket L} (hf : Physical u f) :
    raise L (lower L f) - lower L (raise L f) = (2:ℝ) • Sz L f := by
  change (raise L * lower L - lower L * raise L) f = _
  rw [ladder_bracket]
  funext c
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.sub_apply,Pi.sub_apply,
    number_up,number_dn,sum_sub_distrib,Pi.smul_apply,Sz,diag_apply]
  by_cases h : Valid u c
  · have hnot (x : Site L) : (if x ∈ A c then 0 else f c) = (if x ∉ A c then f c else 0) := by simp
    simp only [hnot]
    rw [← sum_filter,← sum_filter]
    have hc : (A c).card = (B c).card + 2 := h.1
    have ha : univ.filter (fun x => x ∉ A c) = (univ \ A c) := by ext; simp
    rw [ha,filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_sdiff_of_subset (subset_univ _),
      card_univ]
    have hb := card_le_univ (A c)
    rw [vol] at hb ⊢
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hb,hc,Complex.real_smul,Complex.real_smul,sMax]
    push_cast
    ring
  · simp [hf c h]

end Hubbard
