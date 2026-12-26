module

public import FiniteU.Lower

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {u : Option ℝ} {f : Ket L} {m : ℕ} {e S : ℝ}

theorem ground_lower (hL : 4 ≤ L) (hu : 0 ≤ u.getD 0) :
    -256 * X L u ≤ E₀ L u + 8 := by
  obtain ⟨f,hf,he⟩ := ground_exists (nonempty_units hL u)
  obtain ⟨_,_,m,_,hp,hn,hg,hw,_,hz,_,_⟩ := top_rep hL hf.1 (unit_ne hf) he
  cases u with
  | none =>
    have h := projected_positive hL hp
    rw [energy_eigen hg,← add_mul] at h
    rw [X,mul_zero]
    exact nonneg_of_mul_nonneg_left h (mass_pos.mpr hn)
  | some v =>
    have hv : 0 ≤ v := hu
    have h := finite_coarse hL hv hp hw
    rw [energy_eigen hg,← add_mul] at h
    apply le_trans _ (le_of_mul_le_mul_right h (mass_pos.mpr hn))
    rw [X,← mul_div_assoc,← neg_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold sMax at hz
    linarith only [hz]

theorem eigen_lower (hL : 4 ≤ L) (hu : 0 ≤ u.getD 0)
    (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f)
    (hw : Weight m f) (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) :
    (1-1/256)*w L - 512/10^120 * X L u ≤ e + 8 := by
  cases u with
  | none =>
    have h := projected_dilute hL hp hw hm
    rw [X,mul_zero,sub_zero]
    rw [energy_eigen he,← add_mul] at h
    exact le_of_mul_le_mul_right h (mass_pos.mpr hn)
  | some v =>
    have hv : 0 ≤ v := hu
    have h := finite_dilute hL hv hp hw hm
    rw [energy_eigen he,← add_mul] at h
    apply le_trans _ (le_of_mul_le_mul_right h (mass_pos.mpr hn))
    rw [X,← mul_div_assoc]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hm]

theorem spin_lower (hL : 4 ≤ L) (hu : 0 ≤ u.getD 0)
    (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f)
    (hs : Spin S f) (hm : sMax L - S ≤ 1/10^120 * (L:ℝ)^2) :
    (1-1/256)*w L - 512/10^120 * X L u ≤ e + 8 := by
  have hs0 : 0 ≤ S := by
    have h4 : (4:ℝ) ≤ L := by exact_mod_cast hL
    unfold sMax at hm
    linarith only [hm,pow_le_pow_left₀ (by norm_num) h4 2]
  obtain ⟨_,_,m,_,hp',hn',he',hw,_,_,_,hz⟩ := top_rep hL hp hn he
  apply eigen_lower hL hu hp' hn' he' hw
  rw [hz _ hs0 hs,sub_sub_cancel] at hm
  exact hm

theorem X_nonneg (L : ℕ) (hu : 0 ≤ u.getD 0) : 0 ≤ X L u := by
  cases u with
  | none => exact le_rfl
  | some v =>
    change 0 ≤ v at hu
    rw [X]
    positivity

theorem sector_lower (hL : 4 ≤ L) (hu : 0 ≤ u.getD 0)
    (hm : sMax L - S ≤ 1/10^120 * (L:ℝ)^2) :
    (1-1/256)*w L - 512/10^120 * X L u ≤ ES L u S + 8 := by
  by_cases h : (sector L u S).Nonempty
  · obtain ⟨f,hf,he⟩ := sector_exists hL h
    exact spin_lower hL hu hf.1.1 (unit_ne hf.1) he hf.2 hm
  rw [ES,Set.not_nonempty_iff_eq_empty.mp h,Set.image_empty,Real.sInf_empty]
  linarith only [w_bound L,X_nonneg L hu]

end Hubbard
