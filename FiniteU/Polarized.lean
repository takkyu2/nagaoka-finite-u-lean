module

public import FiniteU.Intertwine

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {u : Option ℝ} {f : Ket L} {m : ℕ}

omit [NeZero L] in
theorem w_nonneg (L : ℕ) : 0 ≤ w L := Nagaoka.w_nonneg _

omit [NeZero L] in
theorem w_pos (hL : 2 ≤ L) : 0 < w L := Nagaoka.w_pos hL

omit [NeZero L] in
theorem w_bound (L : ℕ) : w L ≤ 4 := Nagaoka.w_le_four _

omit [NeZero L] in
theorem sMax_nonneg (hL : 2 ≤ L) : 0 ≤ sMax L := Nagaoka.sMax_nonneg hL

theorem Physical.embed (hp : Physical none f) (u : Option ℝ) : Physical u f :=
  fun c h => hp c (fun hc => h ⟨hc.1,fun _ => hc.2 rfl⟩)

theorem energy_split (hp : Physical u f) :
    energy u f = pair (T L f) f + ∑ c, u.getD 0 * D c * normSq (f c) := by
  rw [energy,pair,pair,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : Valid u c
  · rw [H_apply hp h,add_mul,add_re,Complex.real_smul,mul_assoc,mul_conj,re_ofReal_mul,ofReal_re]
  · simp [hp c h]

theorem energy_projected (hp : Physical none f) (u : Option ℝ) :
    energy u f = pair (T L f) f := by
  rw [energy_split (hp.embed u)]
  refine (add_eq_left.mpr (sum_eq_zero fun c _ => ?_))
  by_cases h : Valid none c
  · simp [h.2 rfl]
  · simp [hp c h]

theorem projected_energy (hp : Physical none f) (u : Option ℝ) :
    energy u f = energy none f := by rw [energy_projected hp,energy_projected hp]

theorem polar_trial (hL : 4 ≤ L) (u : Option ℝ) :
    ∃ f : Ket L, Physical u f ∧ f ≠ 0 ∧ Weight 0 f ∧ energy u f = (w L - 8) * mass f := by
  obtain ⟨f,hp,hf⟩ := lift_wave (Nagaoka.polar_physical L)
  have h2 : 2 ≤ L := by omega
  have hm := pull_mass hp
  have he := pull_energy hL hp
  rw [hf] at hm he
  rw [Nagaoka.energy_of_eigen (Nagaoka.polar_eigen h2),hm] at he
  refine ⟨f,hp.embed _,mass_pos.mp ?_,of_pull_weight hp (hf.symm ▸ Nagaoka.polar_weight L),?_⟩
  · linarith only [hm,Nagaoka.mass_pos.mpr (Nagaoka.polar_ne h2)]
  · rw [projected_energy hp]
    change energy none f = (Nagaoka.w L - 8) * mass f
    linarith only [he]

theorem nonempty_sat (hL : 4 ≤ L) (u : Option ℝ) : (sector L u (sMax L)).Nonempty := by
  obtain ⟨f,hp,hn,hw,_⟩ := polar_trial hL u
  have hs : Spin (sMax L) f := by simpa using highest_spin hw hw.raise_zero
  exact ⟨_,normalized_unit hp hn,hs.smul _⟩

theorem nonempty_units (hL : 4 ≤ L) (u : Option ℝ) : (units L u).Nonempty := by
  obtain ⟨f,hf⟩ := nonempty_sat hL u
  exact ⟨f,hf.1⟩

theorem spiral_trial (hL : 4 ≤ L) (u : Option ℝ) :
    E₀ L u + 8 ≤ (1 - 1/128) * w L := by
  obtain ⟨f,hp,hf⟩ := lift_wave (Nagaoka.improved_physical L)
  have hv := variational (hp.embed u)
  rw [projected_energy hp] at hv
  have he := Nagaoka.improved_bound (show 3 ≤ L by omega)
  rw [Nagaoka.dirichlet (Nagaoka.improved_physical L),← hf,pull_energy hL hp,pull_mass hp] at he
  have hm := Nagaoka.improved_pos (show 2 ≤ L by omega)
  rw [← hf,pull_mass hp] at hm
  apply le_of_mul_le_mul_right _ hm
  change (E₀ L u + 8) * (2 * mass f) ≤ (1 - 1/128) * Nagaoka.w L * (2 * mass f)
  linarith only [hv,he]

theorem projected_positive (hL : 4 ≤ L) (hp : Physical none f) :
    0 ≤ energy none f + 8 * mass f := by
  have h := (Nagaoka.kinetic_bounds (pull f)).1
  rw [Nagaoka.dirichlet (pull_phys f),pull_energy hL hp,pull_mass hp] at h
  linarith only [h]

theorem projected_large (hL : 4 ≤ L) (hl : 10^50 ≤ L) (hp : Physical none f) (hw : Weight m f)
    (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) :
    (1-1/256)*w L * mass f ≤ energy none f + 8 * mass f := by
  have h := Nagaoka.explicit_pauli hl (pull_phys f) (pull_weight hw) hm
  rw [Nagaoka.dirichlet (pull_phys f),pull_energy hL hp,pull_mass hp] at h
  change (1-1/256)*Nagaoka.w L * mass f ≤ _
  linarith only [h]

theorem up_bound (hL : 4 ≤ L) (hp : Physical u f) (hw : Weight 0 f) :
    w L * mass f ≤ energy u f + 8 * mass f := by
  have hf : Physical none f := by
    intro c hc
    by_cases h : Valid u c
    · apply hw
      intro hb
      exact hc ⟨h.1,fun _ => by simp [D,card_eq_zero.mp hb]⟩
    · exact hp c h
  have h := Nagaoka.up_lower (show 2 ≤ L by omega) (pull_phys f) (pull_weight hw)
  rw [Nagaoka.dirichlet (pull_phys f),pull_energy hL hf,pull_mass hf] at h
  rw [projected_energy hf]
  change Nagaoka.w L * mass f ≤ _
  linarith only [h]

/-- Below the large-volume threshold the explicit dilute interval
contains no positive integer. The polarized estimate then suffices. -/
theorem projected_dilute (hL : 4 ≤ L) (hp : Physical none f) (hw : Weight m f)
    (hm : (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2) :
    (1-1/256)*w L * mass f ≤ energy none f + 8 * mass f := by
  by_cases hl : 10^50 ≤ L
  · exact projected_large hL hl hp hw hm
  have hz : m = 0 := by
    have hs : (L:ℝ) < 10^50 := by exact_mod_cast (lt_of_not_ge hl)
    have hsq := pow_le_pow_left₀ (by positivity) hs.le 2
    have ht : (m:ℝ) < 1 := by linarith only [hm,hsq]
    have hi : m < 1 := by exact_mod_cast ht
    omega
  subst m
  linarith only [up_bound hL hp hw,mul_nonneg (w_nonneg L) (mass_nonneg f)]

theorem saturated_value (hL : 4 ≤ L) (u : Option ℝ) : EF L u + 8 = w L := by
  apply le_antisymm
  · obtain ⟨f,hp,hn,hw,he⟩ := polar_trial hL u
    have hs : Spin (sMax L) f := by simpa using highest_spin hw hw.raise_zero
    have hv := variational_S hp hs
    rw [he] at hv
    exact le_sub_iff_add_le.mp (le_of_mul_le_mul_right hv (mass_pos.mpr hn))
  · obtain ⟨f,hf,he⟩ := sector_exists hL (nonempty_sat hL u)
    obtain ⟨_,_,k,_,hp,hn,he',hw,_,_,_,hs⟩ := top_rep hL hf.1.1 (unit_ne hf.1) he
    have hk := hs _ (sMax_nonneg (by omega)) hf.2
    have h0 : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 by linarith only [hk])
    subst k
    have hh := up_bound hL hp hw
    rw [energy_eigen he',← add_mul] at hh
    exact le_of_mul_le_mul_right hh (mass_pos.mpr hn)

end Hubbard
