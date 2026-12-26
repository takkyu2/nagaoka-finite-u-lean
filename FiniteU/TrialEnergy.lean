module

public import FiniteU.Product

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

variable {v r : ℝ} {c : Cfg L}

theorem label_sum (hL : 8 ≤ L) (h : Support c) (v r : ℝ) :
    ∑ x ∈ A c, labelEnergy L v r (tag x) =
      2 * stripEnergy L - (v+r) * (fixed L).card := by
  rw [← sum_image (h.inj hL),h.2.2,labels,sum_image (ref_inj hL)]
  obtain ⟨h₁,h₂,h₃⟩ := ref_ne hL
  have hs (x : Site L) (hx : strip x) : labelEnergy L v r (tag x) = stripEnergy L := by
    rw [tag,ite_eq_left (show x.1.val < 2*width L from hx)]
    split <;> rfl
  have hd (x : Site L) (hx : x ∈ fixed L) : labelEnergy L v r (tag x) = -(v+r) := by
    have hy : ¬ x.1.val < 2*width L := (mem_fixed.mp hx).1
    rw [tag,ite_eq_right (by omega : ¬ x.1.val < width L),ite_eq_right hy,labelEnergy]
  rw [reference,sum_insert (by simp [h₁,h₃]),sum_insert h₂,hs _ (ref_strips hL).1,
    hs _ (ref_strips hL).2.1,sum_congr rfl hd,sum_const,nsmul_eq_mul]
  ring

theorem part_sum (hL : 8 ≤ L) (h : Support c) (v r : ℝ) :
    (∑ x ∈ A c, part v r x) + v*D c =
      2 * stripEnergy L - r * (fixed L).card := by
  have hc := card_sdiff_add_card_inter (B c) (A c)
  rw [inter_comm] at hc
  have ht : (D c:ℝ) + ((A c ∩ B c).card:ℝ) = (fixed L).card := by
    rw [← h.1,← Nat.cast_add, D,hc]
  unfold part
  rw [sum_add_distrib,label_sum hL h,← mul_sum]
  simp only [flag,sum_boole,filter_mem_eq_inter,← h.1] at ht ⊢
  linear_combination v * ht

theorem restricted_eigen (hL : 8 ≤ L) (ev : Even L) (hr : (v+r)*r = 1)
    (hn : ψ L r c ≠ 0) :
    H L (some v) (ψ L r) c = (2 * stripEnergy L - r * (fixed L).card) • ψ L r c := by
  have h := support_of_ne hn
  rw [H_apply (physical _ _ _) (h.valid v),T_action hL ev hr hn,Option.getD_some,
    ← part_sum hL h v r,add_smul,Complex.real_smul,Complex.real_smul]

theorem expectation (hL : 8 ≤ L) (ev : Even L) (hr : (v+r)*r = 1) :
    energy (some v) (ψ L r) =
      (2 * stripEnergy L - r * (fixed L).card) * mass (ψ L r) := by
  rw [← pair_self,← pair_smul]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : ψ L r c = 0
  · simp [h]
  rw [restricted_eigen hL ev hr h,Pi.smul_apply]

theorem root (hv : 0 ≤ v) : ∃ r : ℝ, (v+r)*r = 1 ∧ 1/(1+v) ≤ r := by
  let r := (Real.sqrt (v^2+4) - v) / 2
  have he : (v+r)*r = 1 := by
    unfold r
    linear_combination Real.sq_sqrt (show 0 ≤ v^2 + 4 by positivity) / 4
  have h₁ : 0 ≤ r := by
    unfold r
    have hh := Real.sq_sqrt (show 0 ≤ v^2+4 by positivity)
    nlinarith only [hh,Real.sqrt_nonneg (v^2+4),hv]
  have h₂ : r ≤ 1 := by nlinarith only [he,mul_nonneg hv h₁]
  refine ⟨r,he,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [he,mul_le_mul_of_nonneg_right h₂ h₁]

omit [NeZero L] in
theorem strip_bound (hL : 8 ≤ L) : 2 * stripEnergy L + 8 ≤ 12 * w L := by
  have hw : (L:ℝ) ≤ 4 * width L := by
    exact_mod_cast (show L ≤ 4 * width L by unfold width; omega)
  let t := Real.pi / L
  have hL' : (8:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith only [hL']
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hL',Real.pi_lt_four])
  have hh : 0 ≤ θ L := by unfold θ; positivity
  have ha : θ L ≤ 4*t := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,show t * L = Real.pi by exact div_mul_cancel₀ _ hp.ne']
    apply (mul_le_mul_of_nonneg_left hw hh).trans_eq
    rw [mul_left_comm,angle_end]
  have hs : 5/6*t ≤ Real.sin t := by
    have h₃ := pow_le_of_le_one ht ht' (by decide : (3:ℕ) ≠ 0)
    linarith only [Real.sin_ge_sub_cube ht,h₃]
  have hθ := pow_le_pow_left₀ hh ha 2
  have hsin := pow_le_pow_left₀ (by positivity) hs 2
  unfold stripEnergy
  change _ ≤ 12 * (4 * (Real.sin t)^2)
  linarith only [hθ,hsin,sq_nonneg t,Real.one_sub_sq_div_two_le_cos (x:=θ L)]

theorem dimer_trial (hL : 8 ≤ L) (ev : Even L) (hv : 0 ≤ v) :
    E₀ L (some v) + 8 ≤ 12 * w L - X L (some v) / 8 := by
  obtain ⟨r,hr,hb⟩ := root hv
  have h := variational (physical L r v)
  rw [expectation hL ev hr] at h
  have h₀ := le_of_mul_le_mul_right h (mass_pos.mpr (nonzero hL r))
  have hh := mul_le_mul hb (dimer_count hL ev) (by positivity) ((by positivity : 0 ≤ 1/(1+v)).trans hb)
  rw [show 1/(1+v) * ((L:ℝ)^2/8) = X L (some v)/8 by rw [X]; ring] at hh
  linarith only [h₀,hh,strip_bound hL]

end Trial
end Hubbard
