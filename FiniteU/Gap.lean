module

public import FiniteU.TrialEnergy

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {u : Option ℝ} {S : ℝ} {f : Ket L} {m : ℕ}

theorem two_scales (hL : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0) :
    E₀ L u + 8 ≤ 12 * w L - X L u / 8 := by
  have h₁ := spiral_trial hL u
  cases u with
  | none =>
    rw [X]
    linarith only [h₁,w_nonneg L]
  | some v =>
    by_cases ht : 8 ≤ L
    · exact Trial.dimer_trial ht ev hu
    -- On L = 4, 6 the bandwidth bound already makes the first trial sufficient.
    have h₆ : L ≤ 6 := by have := Nat.even_iff.mp ev; omega
    have hv : (L:ℝ)^2 ≤ 36 := by
      have h : (L:ℝ) ≤ 6 := by exact_mod_cast h₆
      linarith only [pow_le_pow_left₀ (by positivity) h 2]
    have hw : 16 ≤ w L * (L:ℝ)^2 := (Nagaoka.w_bounds (show 2 ≤ L by omega)).1
    have hx : X L (some v) ≤ (L:ℝ)^2 :=
      div_le_self (sq_nonneg _) (le_add_of_nonneg_right (show 0 ≤ v from hu))
    linarith only [h₁,hv,hw,hx,mul_le_mul_of_nonneg_left hv (w_nonneg L)]

/-- A single convex combination works at all repulsions. -/
theorem margin (hL : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0) :
    E₀ L u + (w L + X L u)/32768 + 8 ≤
      (1 - 1/256) * w L - 512/10^120 * X L u := by
  have h₁ := spiral_trial hL u
  have h₂ := two_scales hL ev hu
  have he : E₀ L u + 8 ≤ 3999/4000*((1-1/128)*w L) + 1/4000*(12*w L - X L u/8) := by
    linarith only [h₁,h₂]
  linarith only [he,w_nonneg L,X_nonneg L hu]

omit [NeZero L] in
theorem gap_pos (hL : 4 ≤ L) (hu : 0 ≤ u.getD 0) : 0 < (w L + X L u)/32768 :=
  div_pos (add_pos_of_pos_of_nonneg (w_pos (by omega)) (X_nonneg _ hu)) (by norm_num)

theorem gap_sector (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0)
    (hm : sMax L - S ≤ 1/10^120 * (L:ℝ)^2) :
    (w L + X L u)/32768 ≤ ES L u S - E₀ L u := by
  linarith only [margin hl ev hu,sector_lower hl hu hm]

theorem gap_spin (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0)
    (hp : Physical u f) (hs : Spin S f) (hm : sMax L - S ≤ 1/10^120 * (L:ℝ)^2) :
    (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f := by
  have h := gap_sector hl ev hu hm
  exact (mul_le_mul_of_nonneg_right (by linarith only [h] :
    E₀ L u + (w L + X L u)/32768 ≤ ES L u S) (mass_nonneg f)).trans (variational_S hp hs)

theorem gap_weight (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0)
    (hp : Physical u f) (hw : Weight m f) (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) :
    (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f := by
  have hmarg := mul_le_mul_of_nonneg_right (margin hl ev hu) (mass_nonneg f)
  cases u with
  | none =>
    rw [X] at hmarg ⊢
    linarith only [hmarg,projected_dilute hl hp hw hm]
  | some v =>
    change 0 ≤ v at hu
    have h : 512*m/(1+v) ≤ 512/10^120 * X L (some v) := by
      rw [X,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hm]
    linarith only [hmarg,finite_dilute hl hu hp hw hm,
      mul_le_mul_of_nonneg_right h (mass_nonneg f)]

theorem gap_polar (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0) :
    (w L + X L u)/32768 ≤ EF L u - E₀ L u ∧ EF L u - E₀ L u ≤ w L + 256*X L u := by
  exact ⟨gap_sector hl ev hu (by rw [sub_self]; positivity),
    by linarith only [saturated_value hl u,ground_lower hl hu]⟩

theorem sector_drop (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0)
    (he : ES L u S = E₀ L u) : 1/10^120 * (L:ℝ)^2 < sMax L - S := by
  by_contra! hm
  linarith only [gap_sector hl ev hu hm,gap_pos hl hu,he]

theorem vector_drop (hl : 4 ≤ L) (ev : Even L) (hu : 0 ≤ u.getD 0)
    (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = E₀ L u • f) :
    (∀ S, Spin S f → 1/10^120 * (L:ℝ)^2 < sMax L - S) ∧
    (∀ m, Weight m f → 1/10^120 * (L:ℝ)^2 < (m:ℝ)) := by
  have hh := mul_pos (gap_pos hl hu) (mass_pos.mpr hn)
  constructor
  · intro S hs
    by_contra! hm
    linarith only [hh,energy_eigen he,gap_spin hl ev hu hp hs hm]
  · intro m hw
    by_contra! hm
    linarith only [hh,energy_eigen he,gap_weight hl ev hu hp hw hm]

end Hubbard
