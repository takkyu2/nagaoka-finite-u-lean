module

public import FiniteU.Symmetry

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {f : Ket L} {u : Option ℝ} {e S : ℝ} {m : ℕ}

def block (i : ℕ) (f : Ket L) : Ket L :=
  diag (fun c => if (B c).card = i then 1 else 0) f

theorem block_apply (i : ℕ) (f : Ket L) (c : Cfg L) :
    block i f c = if (B c).card = i then f c else 0 := by
  rw [block,diag_apply]
  split <;> simp

theorem block_ne (h : f ≠ 0) : ∃ i, block i f ≠ 0 := by
  by_contra! he
  apply h
  funext c
  simpa [block_apply] using congrFun (he (B c).card) c

theorem block_weight (i : ℕ) (f : Ket L) : Weight i (block i f) := by
  intro c h; simp [block_apply,h]

theorem Physical.block (hf : Physical u f) (i : ℕ) : Physical u (block i f) := by
  intro c h; simp [block_apply,hf c h]

theorem eigen_block (hL : 4 ≤ L) (he : H L u f = e • f) (i : ℕ) :
    H L u (block i f) = e • block i f := by
  have h := (diagonal_H hL u (fun m => if m = i then 1 else 0)).symm.eq
  rw [block,← mul_apply_eq_comp,h,mul_apply_eq_comp,he,map_real]

theorem Spin.block (hs : Spin S f) (i : ℕ) : Spin S (block i f) := by
  have h := (casimir_diag (L:=L) (fun m => if m = i then 1 else 0)).eq
  rw [Spin,Hubbard.block,← mul_apply_eq_comp,h,mul_apply_eq_comp,hs,map_real]

theorem Weight.raised (hw : Weight (m+1) f) : Weight m (raise L f) := by
  intro c h
  rw [raise_apply]
  refine sum_eq_zero fun x _ => ?_
  split
  · rename_i hx
    exact hw _ (by rw [flip_B,card_insert_of_notMem hx.2]; omega)
  · rfl

theorem Weight.raise_zero (hw : Weight 0 f) : raise L f = 0 := by
  funext c
  rw [raise_apply,Pi.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  split
  · rename_i hx
    exact hw _ (by rw [flip_B,card_insert_of_notMem hx.2]; omega)
  · rfl

theorem eigen_raise (he : H L u f = e • f) : H L u (raise L f) = e • raise L f := by
  rw [← mul_apply_eq_comp,← raise_commutes,mul_apply_eq_comp,he,map_real]

theorem Weight.sz (hw : Weight m f) : Sz L f = (sMax L - m) • f := by
  funext c
  by_cases h : (B c).card = m
  · simp only [Sz,diag_apply,Pi.smul_apply,h]
  · simp [Sz,hw c h]

theorem Weight.cas (hw : Weight m f) :
    casimir L f = lower L (raise L f) + ((sMax L - m)*(sMax L - m + 1)) • f := by
  rw [casimir,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.add_apply,
    one_apply_eq_self,map_add,hw.sz,map_real,hw.sz,smul_smul,mul_add,mul_one,add_smul]

theorem highest_spin (hw : Weight m f) (ht : raise L f = 0) : Spin (sMax L - m) f := by
  rw [Spin,hw.cas,ht,map_zero,zero_add]

theorem highest_nonneg (hp : Physical u f) (hn : f ≠ 0) (hw : Weight m f)
    (ht : raise L f = 0) : 0 ≤ sMax L - m := by
  have he := ladder_apply hp
  rw [ht,map_zero,sub_zero,hw.sz] at he
  have h := adj_raise (lower L f) f
  rw [he,pair_smul,pair_smul,pair_self,pair_self] at h
  apply nonneg_of_mul_nonneg_left _ (mass_pos.mpr hn)
  linarith only [h,mass_nonneg (lower L f)]

theorem Spin.raised (hs : Spin S f) (hp : Physical u f) (hw : Weight (m+1) f) :
    Spin S (raise L f) := by
  have hl := ladder_apply hp.raise
  rw [hw.raised.sz] at hl
  have he := hs
  rw [Spin,hw.cas] at he
  have hq := congrArg (raise L) (eq_sub_of_add_eq he)
  rw [map_sub,map_real,map_real] at hq
  rw [Spin,hw.raised.cas,eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hl).symm,hq]
  simp only [smul_smul,← sub_smul,← add_smul]
  congr 1
  push_cast
  ring

theorem spin_unique {R : ℝ} (h₁ : Spin S f) (h₂ : Spin R f) (hn : f ≠ 0)
    (hs : 0 ≤ S) (hr : 0 ≤ R) : S = R := by
  have he : S*(S+1) = R*(R+1) := smul_left_injective ℝ hn (h₁.symm.trans h₂)
  have hz : (S-R)*(S+R+1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))

theorem climb (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f) (hw : Weight m f) :
    ∃ j k : ℕ, j+k = m ∧
      let g := (raise L)^[j] f
      Physical u g ∧ g ≠ 0 ∧ H L u g = e • g ∧ Weight k g ∧ raise L g = 0 ∧
        ∀ S, Spin S f → Spin S g := by
  induction m generalizing f with
  | zero => exact ⟨0,0,rfl,hp,hn,he,hw,hw.raise_zero,fun _ h => h⟩
  | succ m ih =>
    by_cases ht : raise L f = 0
    · exact ⟨0,m+1,Nat.zero_add _,hp,hn,he,hw,ht,fun _ h => h⟩
    obtain ⟨j,k,hjk,hp',hn',he',hw',ht',hs'⟩ := ih hp.raise ht (eigen_raise he) hw.raised
    refine ⟨j+1,k,by omega,?_⟩
    rw [Function.iterate_succ_apply]
    exact ⟨hp',hn',he',hw',ht',fun s h => hs' s (h.raised hp hw)⟩

theorem top_rep (hL : 4 ≤ L) (hp : Physical u f) (hn : f ≠ 0) (he : H L u f = e • f) :
    ∃ i j k : ℕ, j+k = i ∧
      let g := (raise L)^[j] (block i f)
      Physical u g ∧ g ≠ 0 ∧ H L u g = e • g ∧ Weight k g ∧ raise L g = 0 ∧
        0 ≤ sMax L - k ∧ Spin (sMax L - k) g ∧
        ∀ S, 0 ≤ S → Spin S f → S = sMax L - k := by
  obtain ⟨i,hi⟩ := block_ne hn
  obtain ⟨j,k,hjk,hp',hn',he',hw',ht',hs'⟩ :=
    climb (hp.block i) hi (eigen_block hL he i) (block_weight i f)
  have hz := highest_nonneg hp' hn' hw' ht'
  have hs := highest_spin hw' ht'
  exact ⟨i,j,k,hjk,hp',hn',he',hw',ht',hz,hs,
    fun s h hS => spin_unique (hs' s (hS.block i)) hs hn' h hz⟩

end Hubbard
