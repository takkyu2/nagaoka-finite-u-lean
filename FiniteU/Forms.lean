module

public import FiniteU.CAR

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {f g : Ket L} {u : Option ℝ} {S : ℝ}

omit [NeZero L] in
theorem map_real (M : Op L) (e : ℝ) (f : Ket L) : M (e • f) = e • M f := by
  have hr (g : Ket L) : e • g = (e:ℂ) • g := by
    funext c
    exact Complex.real_smul
  rw [hr,map_smul,hr]

omit [NeZero L] in
@[simp] theorem diag_apply (w : Cfg L → ℝ) (f : Ket L) (c : Cfg L) :
    diag w f c = w c • f c := rfl

theorem pair_comm (f g : Ket L) : pair f g = pair g f := by
  refine sum_congr rfl fun c _ => ?_
  simp only [mul_re, conj_re, conj_im]
  ring

@[simp] theorem pair_self (f : Ket L) : pair f f = mass f := by
  simp only [pair,mul_conj,ofReal_re,mass]

theorem pair_add (f g h : Ket L) : pair (f+g) h = pair f h + pair g h := by
  simp only [pair,Pi.add_apply,add_mul,add_re,sum_add_distrib]

theorem pair_sub (f g h : Ket L) : pair (f-g) h = pair f h - pair g h := by
  simp only [pair,Pi.sub_apply,sub_mul,sub_re,sum_sub_distrib]

theorem pair_smul (r : ℝ) (f g : Ket L) : pair (r • f) g = r * pair f g := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, re_ofReal_mul, mul_sum]

theorem pair_smul' (r : ℝ) (f g : Ket L) : pair f (r • g) = r * pair f g := by
  rw [pair_comm,pair_smul,pair_comm g]

theorem pair_sub' (f g h : Ket L) : pair f (g-h) = pair f g - pair f h := by
  rw [pair_comm,pair_sub,pair_comm g,pair_comm h]

theorem pair_add' (f g h : Ket L) : pair f (g+h) = pair f g + pair f h := by
  rw [pair_comm,pair_add,pair_comm g,pair_comm h]

theorem pair_sum {ι : Type} (s : Finset ι) (v : ι → Ket L) (g : Ket L) :
    pair (∑ i ∈ s, v i) g = ∑ i ∈ s, pair (v i) g := by
  simp only [pair,Finset.sum_apply,sum_mul,Complex.re_sum]
  exact sum_comm

theorem mass_nonneg (f : Ket L) : 0 ≤ mass f := sum_nonneg fun _ _ => normSq_nonneg _

theorem point_le_mass (f : Ket L) (c : Cfg L) : normSq (f c) ≤ mass f :=
  single_le_sum (f := fun i => normSq (f i)) (fun _ _ => normSq_nonneg _) (mem_univ c)

@[simp] theorem mass_zero : mass (0 : Ket L) = 0 := by simp [mass]

@[simp] theorem mass_eq_zero : mass f = 0 ↔ f = 0 := by
  refine ⟨fun hf => ?_,fun h => h.symm ▸ mass_zero⟩
  funext c
  exact normSq_eq_zero.mp (le_antisymm ((point_le_mass f c).trans_eq hf) (normSq_nonneg _))

theorem mass_pos : 0 < mass f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (mass_nonneg f),ne_comm,Ne,mass_eq_zero]

theorem mass_smul (r : ℝ) (f : Ket L) : mass (r • f) = r^2 * mass f := by
  rw [← pair_self,pair_smul,pair_smul',pair_self,sq,mul_assoc]

theorem pair_ext (h : ∀ v, pair f v = pair g v) : f = g := by
  have ht := h (f-g)
  apply sub_eq_zero.mp
  rw [← mass_eq_zero,← pair_self,pair_sub,ht,sub_self]

theorem energy_eigen {e : ℝ} (he : H L u f = e • f) : energy u f = e * mass f := by
  rw [energy,he,pair_smul,pair_self]

theorem energy_smul (u : Option ℝ) (r : ℝ) (f : Ket L) :
    energy u (r • f) = r^2 * energy u f := by
  rw [energy,map_real,pair_smul,pair_smul',sq,mul_assoc]; rfl

theorem cut_apply (u : Option ℝ) (f : Ket L) (c : Cfg L) :
    cut L u f c = if Valid u c then f c else 0 := by
  simp only [cut,diag_apply]
  split <;> simp

theorem Physical.cut_eq (hf : Physical u f) : cut L u f = f := by
  funext c
  rw [cut_apply]
  split
  · rfl
  · exact (hf c (by assumption)).symm

theorem physical_cut (u : Option ℝ) (f : Ket L) : Physical u (cut L u f) := by
  intro c h
  rw [cut_apply,ite_eq_right h]

theorem physical_H (u : Option ℝ) (f : Ket L) : Physical u (H L u f) :=
  physical_cut u _

theorem Physical.sub (hf : Physical u f) (hg : Physical u g) : Physical u (f-g) := by
  intro c h
  simp [hf c h,hg c h]

theorem Physical.smul (hf : Physical u f) (r : ℝ) : Physical u (r • f) := by
  intro c h
  simp [hf c h]

theorem Spin.sub (hf : Spin S f) (hg : Spin S g) : Spin S (f-g) := by
  rw [Spin,map_sub,hf,hg,smul_sub]

theorem Spin.smul (hf : Spin S f) (r : ℝ) : Spin S (r • f) := by
  rw [Spin,map_real,hf,smul_comm]

theorem H_apply (hf : Physical u f) {c : Cfg L} (hc : Valid u c) :
    H L u f c = T L f c + (u.getD 0 * D c) • f c := by
  simp only [H,mul_apply_eq_comp,hf.cut_eq,cut_apply,hc,ite_true,LinearMap.add_apply,
    Pi.add_apply,diag_apply]

end Hubbard
