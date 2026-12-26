module

public import FiniteU.Gap

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

/-- The full occupation matrices, independent of the constraint. -/
def n (s : Bool) (x : Site L) : Op L := create (x,s) * destroy (x,s)
def number (L : ℕ) [NeZero L] : Op L := ∑ x, (n true x + n false x)
def interaction (L : ℕ) [NeZero L] : Op L := ∑ x, n true x * n false x

theorem interaction_eq : interaction L = diag (fun c => (D c:ℝ)) := by
  refine LinearMap.ext fun f => funext fun c => ?_
  change (∑ x, oneBody (x,true) (x,true) * oneBody (x,false) (x,false)) f c = _
  simp only [LinearMap.sum_apply,Finset.sum_apply,mul_apply_eq_comp,number_up,number_dn]
  have he (x : Site L) : (if x ∈ A c then (0:ℂ) else if x ∈ B c then f c else 0) =
      if x ∈ B c \ A c then f c else 0 := by
    simp only [mem_sdiff]; split_ifs <;> first | rfl | tauto
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,diag_apply,D,
    Complex.real_smul,ofReal_natCast]

theorem number_apply (f : Ket L) (c : Cfg L) :
    number L f c = ((L:ℝ)^2 - (A c).card + (B c).card) • f c := by
  change (∑ x, (oneBody (x,true) (x,true) + oneBody (x,false) (x,false))) f c = _
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.add_apply,Pi.add_apply,
    number_up,number_dn,sum_add_distrib]
  have hnot (x : Site L) : (if x ∈ A c then 0 else f c) = (if x ∉ A c then f c else 0) := by simp
  have ha : univ.filter (fun x => x ∉ A c) = (univ \ A c) := by ext; simp
  simp only [hnot,← sum_filter,ha,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _),vol,
      Complex.real_smul]
  push_cast
  ring

theorem physical_iff (u : Option ℝ) (f : Ket L) :
    Physical u f ↔ number L f = ((L:ℝ)^2-2) • f ∧ (u = none → interaction L f = 0) := by
  rw [interaction_eq]
  constructor
  · intro hp
    constructor
    · funext c
      rw [number_apply,Pi.smul_apply]
      by_cases h : Valid u c
      · rw [h.1]
        push_cast
        congr 1
        ring
      · rw [hp c h,smul_zero,smul_zero]
    · intro he
      subst u
      funext c
      by_cases h : Valid none c
      · simp [h.2 rfl]
      · simp [hp c h]
  · rintro ⟨he,hd⟩ c h
    by_contra hn
    apply h
    constructor
    · have hc := congrFun he c
      rw [number_apply,Pi.smul_apply] at hc
      have ht := smul_left_injective ℝ hn hc
      exact_mod_cast (show ((A c).card:ℝ) = (B c).card + 2 by linarith only [ht])
    · intro hu
      have hc := congrFun (hd hu) c
      rw [diag_apply,Pi.zero_apply] at hc
      exact_mod_cast (smul_eq_zero.mp hc).resolve_right hn

theorem Sz_electronic {f : Ket L} {u : Option ℝ} (hp : Physical u f) :
    (2:ℝ) • Sz L f = (∑ x, (n true x - n false x)) f := by
  rw [← ladder_apply hp,← mul_apply_eq_comp,← mul_apply_eq_comp,← LinearMap.sub_apply,
      ladder_bracket]
  rfl

theorem cut_product (u : Option ℝ) : cut L u * cut L none = cut L none := by
  refine LinearMap.ext fun f => (physical_cut none f).embed u |>.cut_eq

theorem compression (u : Option ℝ) : cut L none * H L u * cut L none = H L none := by
  refine LinearMap.ext fun f => funext fun c => ?_
  simp only [mul_apply_eq_comp]
  rw [show H L none f = H L none (cut L none f) by
    rw [H,mul_apply_eq_comp,mul_apply_eq_comp _ (cut L none) _,(physical_cut none f).cut_eq]]
  by_cases hc : Valid none c
  · have hu : Valid u c := ⟨hc.1,fun _ => hc.2 rfl⟩
    rw [cut_apply,ite_eq_left hc,H_apply ((physical_cut none f).embed u) hu,
      H_apply (physical_cut none f) hc,hc.2 rfl]
    simp
  · rw [cut_apply,ite_eq_right hc,physical_H _ _ c hc]

end Hubbard
