module

public import FiniteU.Highest

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {u : Option ℝ} {f g : Ket L} {e S : ℝ}

theorem continuous_op (P : Op L) : Continuous P := by
  have hf : (fun f : Ket L => P f) = fun f => ∑ c, f c • P (Pi.single c 1) := by
    funext f
    have he : (∑ c, f c • (Pi.single c 1 : Ket L)) = f := by
      funext d
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul] using (congrArg P he).symm
  rw [show (⇑P) = _ from hf]
  exact continuous_finsetSum _ fun c _ => (continuous_apply c).smul continuous_const

theorem continuous_mass : Continuous (mass (L:=L)) :=
  continuous_finsetSum _ fun c _ => continuous_normSq.comp (continuous_apply c)

theorem compact_units : IsCompact (units L u) := by
  have hc : IsClosed {f : Ket L | Physical u f} := by
    simp only [Physical, Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply c) continuous_const
  have h : IsClosed (units L u) := hc.inter (isClosed_eq continuous_mass continuous_const)
  refine (isCompact_closedBall (0 : Ket L) 1).of_isClosed_subset h ?_
  intro f hf
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_
  have he := (point_le_mass f c).trans_eq hf.2
  rw [← Complex.sq_norm] at he
  nlinarith

theorem compact_sector : IsCompact (sector L u S) := by
  have hc : IsClosed (sector L u S) :=
    (compact_units (L:=L) (u:=u)).isClosed.inter (isClosed_eq (continuous_op (casimir L))
      (continuous_id.const_smul (S*(S+1))))
  exact compact_units.of_isClosed_subset hc fun _ h => h.1

theorem continuous_energy : Continuous (energy (L:=L) u) := by
  refine continuous_finsetSum _ fun c _ => continuous_re.comp ?_
  exact ((continuous_apply c).comp (continuous_op (H L u))).mul
    (continuous_conj.comp (continuous_apply c))

theorem minimum {s : Set (Ket L)} (hs : IsCompact s) (hne : s.Nonempty) (u : Option ℝ) :
    ∃ f ∈ s, energy u f = sInf (energy u '' s) ∧ ∀ g ∈ s, energy u f ≤ energy u g := by
  obtain ⟨f,hf,hm⟩ := hs.exists_isMinOn hne continuous_energy.continuousOn
  have hl : IsLeast (energy u '' s) (energy u f) := by
    refine ⟨⟨f,hf,rfl⟩, ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact hm hg
  exact ⟨f,hf,hl.csInf_eq.symm,fun _ h => hm h⟩

def normalized (f : Ket L) := (Real.sqrt (mass f))⁻¹ • f

theorem normalized_unit (hp : Physical u f) (hn : f ≠ 0) : normalized f ∈ units L u := by
  refine ⟨hp.smul _,?_⟩
  rw [normalized,mass_smul,inv_pow,Real.sq_sqrt (mass_nonneg _),inv_mul_cancel₀ (mass_pos.mpr hn).ne']

theorem unit_ne (hf : f ∈ units L u) : f ≠ 0 :=
  mass_pos.mp (zero_lt_one.trans_eq hf.2.symm)

theorem unit_bound (hf : f ∈ units L u) : E₀ L u ≤ energy u f := by
  obtain ⟨g,_,he,hm⟩ := minimum compact_units ⟨f,hf⟩ u
  exact he.symm.trans_le (hm _ hf)

theorem sector_bound (hf : f ∈ sector L u S) : ES L u S ≤ energy u f := by
  obtain ⟨g,_,he,hm⟩ := minimum compact_sector ⟨f,hf⟩ u
  exact he.symm.trans_le (hm _ hf)

theorem denorm (he : e ≤ energy u (normalized f)) (hn : f ≠ 0) :
    e * mass f ≤ energy u f := by
  rw [normalized,energy_smul,inv_pow,Real.sq_sqrt (mass_nonneg _),← div_eq_inv_mul] at he
  exact (le_div_iff₀ (mass_pos.mpr hn)).mp he

theorem variational (hp : Physical u f) : E₀ L u * mass f ≤ energy u f := by
  by_cases hn : f = 0
  · simp [hn,energy,pair]
  exact denorm (unit_bound (normalized_unit hp hn)) hn

theorem variational_S (hp : Physical u f) (hs : Spin S f) : ES L u S * mass f ≤ energy u f := by
  by_cases hn : f = 0
  · simp [hn,energy,pair]
  exact denorm (sector_bound ⟨normalized_unit hp hn,hs.smul _⟩) hn

/-- Test against the residual with a step determined by its own quadratic form.
No a priori bound on the norm of the interaction is needed. -/
theorem minimizer (he : energy u f = e * mass f)
    (hg : g = H L u f - e • f)
    (hb : e * mass g ≤ energy u g)
    (h : ∀ t : ℝ, e * mass (f - t • g) ≤ energy u (f - t • g)) :
    H L u f = e • f := by
  by_contra hn
  have hp := mass_pos.mpr (show g ≠ 0 by rwa [hg,Ne,sub_eq_zero])
  let a := energy u g - e * mass g
  have ha : 0 < a+1 := by unfold a; linarith only [hb]
  let t := mass g / (a+1)
  have ht : 0 < t := div_pos hp ha
  have ht' : t*(a+1) = mass g := div_mul_cancel₀ _ ha.ne'
  have hf : pair (H L u f) g - e * pair f g = mass g := by
    rw [← pair_smul,← pair_sub,← hg,pair_self]
  have hh := h t
  rw [← pair_self,energy,map_sub,map_real,pair_sub,pair_sub',pair_sub',
    pair_smul,pair_smul,pair_smul',pair_smul',pair_self,pair_self,
    pair_sub,pair_sub',pair_sub',pair_smul,pair_smul,pair_smul',pair_smul',
    adj_H u g f,pair_comm g (H L u f),pair_comm g f] at hh
  have hc : 2 * mass g ≤ t * a := by
    apply le_of_mul_le_mul_left _ ht
    unfold a energy
    unfold energy at he
    linarith only [hh,he,congrArg (t * ·) hf]
  linarith only [hc,ht',ht,hp]

theorem ground_exists (hn : (units L u).Nonempty) :
    ∃ f ∈ units L u, H L u f = E₀ L u • f := by
  obtain ⟨f,hf,he,_⟩ := minimum compact_units hn u
  have hp := (physical_H u f).sub (hf.1.smul (E₀ L u))
  refine ⟨f,hf,minimizer ?_ rfl (variational hp) (fun t => variational (hf.1.sub (hp.smul t)))⟩
  rwa [hf.2,mul_one]

theorem sector_exists (hL : 4 ≤ L) (hn : (sector L u S).Nonempty) :
    ∃ f ∈ sector L u S, H L u f = ES L u S • f := by
  obtain ⟨f,hf,he,_⟩ := minimum compact_sector hn u
  have hp := (physical_H u f).sub (hf.1.1.smul (ES L u S))
  have hs := (hf.2.hop hL u).sub (hf.2.smul (ES L u S))
  refine ⟨f,hf,minimizer ?_ rfl (variational_S hp hs)
    (fun t => variational_S (hf.1.1.sub (hp.smul t)) (hf.2.sub (hs.smul t)))⟩
  rwa [hf.1.2,mul_one]

theorem ground_sector (hL : 4 ≤ L) (hn : (units L u).Nonempty) :
    ∃ S : ℝ, 0 ≤ S ∧ (sector L u S).Nonempty ∧ ES L u S = E₀ L u := by
  obtain ⟨f,hf,he⟩ := ground_exists hn
  obtain ⟨_,_,m,_,hp,hn',he',_,_,hz,hs,_⟩ := top_rep hL hf.1 (unit_ne hf) he
  have hne : (sector L u (sMax L - m)).Nonempty :=
    ⟨_,normalized_unit hp hn',hs.smul _⟩
  refine ⟨_,hz,hne,le_antisymm ?_ ?_⟩
  · have h := variational_S hp hs
    rw [energy_eigen he'] at h
    exact le_of_mul_le_mul_right h (mass_pos.mpr hn')
  obtain ⟨g,hg,heg,_⟩ := minimum compact_sector hne u
  exact (unit_bound hg.1).trans_eq heg

end Hubbard
