module

public import FiniteU.Sectors

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

/-- The entire spin-orbital Fock basis, adjunction and all three CAR. -/
theorem canonical_electrons (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    Fintype.card (Site L) = L^2 ∧ Fintype.card (Cfg L) = 2^(L^2 * 2) ∧
    (shifts (L:=L)).card = 4 ∧ (0 : Site L) ∉ shifts ∧
    (∀ i : Mode L, ∀ f g, pair (destroy i f) g = pair f (create i g)) ∧
    ∀ i j : Mode L,
      create i * create j + create j * create i = 0 ∧
      destroy i * destroy j + destroy j * destroy i = 0 ∧
      destroy i * create j + create j * destroy i = if i = j then 1 else 0 := by
  exact ⟨vol L,by rw [Fintype.card_finset,Fintype.card_prod,vol,Fintype.card_bool],
    (Nagaoka.four_distinct hL).1,(Nagaoka.four_distinct hL).2,fun i => adj_destroy i,
    fun i j => ⟨car_cc i j,car_dd i j,car_dc i j⟩⟩

/-- Only particle number is restricted at finite u. At infinity the
additional constraint is the kernel of the on-site repulsion. -/
theorem electronic_model (L : ℕ) [NeZero L] (u : Option ℝ) :
    (∀ f : Ket L, Physical u f ↔ number L f = ((L:ℝ)^2-2) • f ∧
      (u = none → interaction L f = 0)) ∧
    interaction L = diag (fun c => (D c:ℝ)) ∧
    (∀ f : Ket L, Physical u f →
      (2:ℝ) • Sz L f = (∑ x, (n true x - n false x)) f) ∧
    cut L none * H L u * cut L none = H L none := by
  exact ⟨physical_iff u,interaction_eq,fun _ => Sz_electronic,compression u⟩

/-- Exact staggered equivalence to the conventional negative hopping. -/
theorem staggered_sign (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L) (u : Option ℝ) :
    casimir L * gauge L = gauge L * casimir L ∧
    ∀ f : Ket L, gauge L (gauge L f) = f ∧ mass (gauge L f) = mass f ∧
      (Physical u f → Physical u (gauge L f)) ∧
      H L u (gauge L f) = gauge L (Hminus L u f) := by
  refine ⟨gauge_spin,fun f => ⟨gauge_twice f,gauge_mass f,?_,gauge_H hL ev u f⟩⟩
  intro hf c hc
  simp [gauge,hf c hc]

/-- Energy and spin are compatible throughout the Fock space. -/
theorem spin_symmetry (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ) :
    (∀ f g, pair (H L u f) g = pair f (H L u g)) ∧
    (∀ f g, pair (raise L f) g = pair f (lower L g)) ∧
    raise L * H L u = H L u * raise L ∧ lower L * H L u = H L u * lower L ∧
    casimir L * H L u = H L u * casimir L := by
  exact ⟨adj_H u,adj_raise,raise_commutes u,lower_commutes u,casimir_H hL u⟩

/-- Attainment, exact set of physical total spins and existence of a
minimizing spin sector. The same statements include the projected endpoint. -/
theorem finite_spectrum (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ) :
    (∃ f ∈ units L u, H L u f = E₀ L u • f) ∧
    (∀ S, 0 ≤ S → ((sector L u S).Nonempty ↔
      ∃ m : ℕ, 2*m+2 ≤ L^2 ∧ S = sMax L - m)) ∧
    (∀ S, (sector L u S).Nonempty → ∃ f ∈ sector L u S, H L u f = ES L u S • f) ∧
    ∃ S, 0 ≤ S ∧ (sector L u S).Nonempty ∧ ES L u S = E₀ L u := by
  have hn := nonempty_units hL u
  exact ⟨ground_exists hn,allowed_spin hL u,fun _ => sector_exists hL,ground_sector hL hn⟩

/-- Select a magnetic component of the supplied eigenstate and raise it. -/
theorem highest_weight (L : ℕ) [NeZero L] (hL : 4 ≤ L) (u : Option ℝ)
    (f : Ket L) (e : ℝ) (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f) :
    ∃ i j m : ℕ, j+m = i ∧
      let g := (raise L)^[j] (block i f)
      Physical u g ∧ g ≠ 0 ∧ H L u g = e • g ∧ Weight m g ∧ raise L g = 0 ∧
        0 ≤ sMax L - m ∧ Spin (sMax L - m) g ∧
        ∀ S, 0 ≤ S → Spin S f → S = sMax L - m := by
  exact top_rep hL hp hn he

/-- Finite-u form estimates, with no eigenvector or highest-weight hypothesis. -/
theorem finite_repulsion (L : ℕ) [NeZero L] (hL : 4 ≤ L) (v : ℝ) (hv : 0 ≤ v)
    (m : ℕ) (f : Ket L) (hp : Physical (some v) f) (hw : Weight m f) :
    -(512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f ∧
    ((m:ℝ) ≤ 1/10^120 * (L:ℝ)^2 →
      ((1-1/256)*w L - 512 * m / (1+v)) * mass f ≤ energy (some v) f + 8 * mass f) := by
  exact ⟨finite_coarse hL hv hp hw,finite_dilute hL hv hp hw⟩

/-- The fully polarized energy and two competing variational upper bounds. -/
theorem energy_bounds (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) :
    EF L u + 8 = w L ∧ -256 * X L u ≤ E₀ L u + 8 ∧
    E₀ L u + 8 ≤ (1 - 1/128) * w L ∧
    E₀ L u + 8 ≤ 12 * w L - X L u / 8 := by
  exact ⟨saturated_value hL u,ground_lower hL hu,spiral_trial hL u,two_scales hL ev hu⟩

/-- Exclusion holds for arbitrary vectors of a given weight or total spin. -/
theorem exclusion (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) (f : Ket L) (hp : Physical u f) :
    (∀ m : ℕ, Weight m f → (m:ℝ) ≤ 1/10^120 * (L:ℝ)^2 →
      (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f) ∧
    (∀ S : ℝ, Spin S f → sMax L - S ≤ 1/10^120 * (L:ℝ)^2 →
      (E₀ L u + (w L + X L u)/32768) * mass f ≤ energy u f) := by
  exact ⟨fun _ => gap_weight hL ev hu hp,fun _ => gap_spin hL ev hu hp⟩

/-- Every ground vector of definite spin or magnetic weight. -/
theorem ground_vectors (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) (f : Ket L)
    (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = E₀ L u • f) :
    (∀ S, Spin S f → 1/10^120 * (L:ℝ)^2 < sMax L - S) ∧
    (∀ m, Weight m f → 1/10^120 * (L:ℝ)^2 < (m:ℝ)) := by
  exact vector_drop hL ev hu hp hn he

/-- Uniform in the box, the repulsion (including zero and infinity), and
the choice of multiplet. Energies are total energies in hopping units. -/
theorem macroscopic_spin_drop (L : ℕ) [NeZero L] (hL : 4 ≤ L) (ev : Even L)
    (u : Option ℝ) (hu : 0 ≤ u.getD 0) :
    EF L u + 8 = w L ∧
    0 < (w L + X L u)/32768 ∧
    (w L + X L u)/32768 ≤ EF L u - E₀ L u ∧ EF L u - E₀ L u ≤ w L + 256*X L u ∧
    (∀ S : ℝ, sMax L - S ≤ 1/10^120 * (L:ℝ)^2 →
      (w L + X L u)/32768 ≤ ES L u S - E₀ L u) ∧
    (∃ S : ℝ, 0 ≤ S ∧ (sector L u S).Nonempty ∧ ES L u S = E₀ L u) ∧
    ∀ S : ℝ, ES L u S = E₀ L u → 1/10^120 * (L:ℝ)^2 < sMax L - S := by
  obtain ⟨hl,hr⟩ := gap_polar hL ev hu
  exact ⟨saturated_value hL u,gap_pos hL hu,hl,hr,fun _ => gap_sector hL ev hu,
    ground_sector hL (nonempty_units hL u),fun _ => sector_drop hL ev hu⟩

end Hubbard
