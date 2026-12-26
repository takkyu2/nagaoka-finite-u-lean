module

public import FiniteU.Schur

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def scale (v : ℝ) : ℝ := if v < 17 then 1 else 32 / (1+v)

theorem scale_pos {v : ℝ} (hv : 0 ≤ v) : 0 < scale v := by
  unfold scale
  split <;> positivity

theorem row_scalar {v k a d m : ℝ} (hv : 0 ≤ v) (hk : k ≤ 4)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (had : a ≤ d) (hd : d ≤ m) :
    a * (8+8*d) + 8 * scale v * m + 8 * (scale v)⁻¹ * d + (k-8)*a ≤
      v*d + 512 * m / (1+v) := by
  have hd0 := ha.trans had
  have hm := hd0.trans hd
  have hs : a * (8+8*d) + (k-8)*a ≤ 12*d := by
    linarith only [mul_le_mul_of_nonneg_right hk ha,mul_le_mul_of_nonneg_right ha' hd0,had]
  unfold scale
  split
  · rename_i h
    have hp : 28*m ≤ 512*m/(1+v) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h.le hm,hm]
    rw [inv_one]
    linarith only [hs,hd,hp,mul_nonneg hv hd0]
  · rename_i h
    have h₁ : 8 * (32 / (1+v)) * m ≤ 512 * m / (1+v) := by
      rw [← mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [hm]) (by positivity)
    rw [inv_div]
    linarith only [h₁,hs,mul_le_mul_of_nonneg_right (le_of_not_gt h) hd0,hd0]

theorem row_bound (hL : 4 ≤ L) {v k : ℝ} (hv : 0 ≤ v) (hk : k ≤ 4)
    {c : Cfg L} (hc : Valid (some v) c) :
    row (scale v) c + (k-8)*keep c ≤ v*D c + 512 * (B c).card / (1+v) := by
  have ha : 0 ≤ keep c ∧ keep c ≤ 1 ∧ keep c ≤ (D c:ℝ) := by
    unfold keep
    split
    · simp
    · rename_i hd
      exact ⟨zero_le_one,le_rfl,by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd⟩
  have hb : (D c:ℝ) ≤ (B c).card := by
    exact_mod_cast (card_le_card (sdiff_subset (s:=B c) (t:=A c)))
  exact (add_le_add_left (row_le hL (scale_pos hv) hc) _).trans
    (row_scalar hv hk ha.1 ha.2.1 ha.2.2 hb)

variable {v k : ℝ} {m : ℕ} {f : Ket L}

theorem onsite_bound (hL : 4 ≤ L) (hv : 0 ≤ v) (hk : k ≤ 4)
    (hp : Physical (some v) f) (hw : Weight m f) (c : Cfg L) :
    row (scale v) c * normSq (f c) + (k-8)*normSq (f c) ≤
      v*D c * normSq (f c) + (512 * m / (1+v)) * normSq (f c) +
        (k-8)*normSq (proj f c) := by
  by_cases hn : f c = 0
  · simp [hn,proj]
  have hc : Valid (some v) c := of_not_not fun h => hn (hp _ h)
  have hm : (B c).card = m := of_not_not fun h => hn (hw _ h)
  have ht := mul_le_mul_of_nonneg_right (row_bound hL hv hk hc) (normSq_nonneg (f c))
  rw [hm] at ht
  by_cases hd : D c = 0
  · simp only [keep,proj,hd,ite_true] at ht ⊢
    linarith only [ht]
  · simp only [keep,proj,hd,ite_false,map_zero] at ht ⊢
    linarith only [ht]

theorem finite_lower (hL : 4 ≤ L) (hv : 0 ≤ v) (hk : k ≤ 4)
    (hp : Physical (some v) f) (hw : Weight m f)
    (he : k * mass (proj f) ≤ energy none (proj f) + 8 * mass (proj f)) :
    (k - 512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f := by
  have hb := sum_le_sum (s:=univ) (fun c _ => onsite_bound hL hv hk hp hw c)
  simp only [sum_add_distrib,← mul_sum] at hb
  have hq := kinetic_compare hL (scale_pos hv) f
  rw [energy_projected hp.proj] at he
  rw [energy_split hp,Option.getD_some]
  unfold mass at he ⊢
  linarith only [hb,hq,he]

theorem finite_coarse (hL : 4 ≤ L) (hv : 0 ≤ v)
    (hp : Physical (some v) f) (hw : Weight m f) :
    -(512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f := by
  simpa only [zero_sub] using finite_lower hL hv (by norm_num : (0:ℝ) ≤ 4) hp hw
    (by rw [zero_mul]; exact projected_positive hL hp.proj)

theorem finite_dilute (hL : 4 ≤ L) (hv : 0 ≤ v)
    (hp : Physical (some v) f) (hw : Weight m f) (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) :
    ((1-1/256)*w L - 512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f :=
  finite_lower hL hv (by linarith only [w_bound L] : (1-1/256)*w L ≤ 4)
    hp hw (projected_dilute hL hp.proj hw.proj hm)

end Hubbard
