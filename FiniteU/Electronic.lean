module

public import FiniteU.Polarized

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

/-- The two copies of each vacancy pair account for the square root. -/
def orderedState (f : Ket L) : Nagaoka.Wave (Site L) :=
  (Real.sqrt 2)⁻¹ • pull f

def electrons (r : Nagaoka.OrderingOf (Site L)) (f : Ket L) :=
  Nagaoka.unordered r (orderedState f)

theorem orderedState_phys (f : Ket L) : Nagaoka.Physical (orderedState f) :=
  (pull_phys f).smul _

theorem orderedState_mass {f : Ket L} (hp : Physical none f) :
    Nagaoka.mass (orderedState f) = mass f := by
  rw [orderedState,Nagaoka.mass_smul,pull_mass hp,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem electronic_map (hL : 4 ≤ L) (r : Nagaoka.OrderingOf (Site L)) {f : Ket L}
    (hp : Physical none f) :
    Nagaoka.Electron (electrons r f) ∧
    Nagaoka.mass (electrons r f) / 2 = mass f ∧
    Nagaoka.electronH r (electrons r f) = electrons r (H L none f) := by
  have he := Nagaoka.unordered_electron r (orderedState_phys f)
  refine ⟨he,?_,?_⟩
  · rw [← Nagaoka.ordered_mass r,electrons,Nagaoka.ordered_inv,orderedState_mass hp]
  · apply Function.LeftInverse.injective (show Function.LeftInverse (Nagaoka.unordered r)
        (Nagaoka.ordered r) from Nagaoka.unordered_inv r)
    rw [electrons,electrons,Nagaoka.gauge_intertwines r (by omega) he,
      Nagaoka.ordered_inv,Nagaoka.ordered_inv,orderedState,orderedState,Nagaoka.H_smul,
      pull_H hL hp]

theorem electronic_onto (r : Nagaoka.OrderingOf (Site L))
    {F : Nagaoka.Wave (Site L)} (hF : Nagaoka.Electron F) :
    ∃ f : Ket L, Physical none f ∧ electrons r f = F := by
  obtain ⟨f,hp,he⟩ := lift_wave ((Nagaoka.ordered_physical r hF).smul (Real.sqrt 2))
  refine ⟨f,hp,?_⟩
  rw [electrons,orderedState,he,inv_smul_smul₀ (by positivity : Real.sqrt 2 ≠ 0),
    Nagaoka.unordered_inv]

end Hubbard
