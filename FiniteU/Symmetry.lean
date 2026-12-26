module

public import FiniteU.Bilinear

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def flipDown (x : Site L) (c : Cfg L) := insert (x,false) (insert (x,true) c)

variable {x : Site L} {c : Cfg L} {u : Option ℝ} {f : Ket L}

theorem flip_A (x : Site L) (c : Cfg L) : A (flipDown x c) = insert x (A c) := by
  ext z; simp [flipDown]

theorem flip_B (x : Site L) (c : Cfg L) : B (flipDown x c) = insert x (B c) := by
  ext z; simp [flipDown]

theorem flip_D (h : x ∉ B c) : D (flipDown x c) = D c := by
  have hd : B (flipDown x c) \ A (flipDown x c) = B c \ A c := by
    rw [flip_A,flip_B]
    ext z
    by_cases he : z = x
    · subst z; simp only [mem_sdiff,mem_insert,h]; tauto
    · simp only [mem_sdiff,mem_insert,he,false_or]
  exact congrArg card hd

theorem flip_valid (ha : x ∉ A c) (hb : x ∉ B c) :
    Valid u (flipDown x c) ↔ Valid u c := by
  rw [Valid,flip_A,flip_B,card_insert_of_notMem ha,card_insert_of_notMem hb,flip_D hb,Valid]
  exact and_congr (by omega) Iff.rfl

theorem raise_local (x : Site L) (f : Ket L) (c : Cfg L) :
    oneBody (x,true) (x,false) f c =
      if x ∉ A c ∧ x ∉ B c then f (flipDown x c) else 0 := by
  by_cases ha : (x,true) ∈ c
  · simp [oneBody,create,destroy,bit_apply,ha]
  have ho : (x,false) ≠ (x,true) := by simp
  by_cases hb : (x,false) ∈ c
  · simp [oneBody,create,destroy,bit_apply,ha,hb,toggle_other ho]
  have hs : sign (x,true) c = sign (x,false) c := by
    have he : c.filter (fun i => index i < index (x,true)) =
        c.filter (fun i => index i < index (x,false)) := by
      ext i
      simp only [mem_filter]
      by_cases hi : i ∈ c
      · have hn := index_inj.ne (show i ≠ (x,false) by rintro rfl; contradiction)
        simp only [hi,true_and,index,Bool.toNat_true,Bool.toNat_false] at *
        omega
      · simp [hi]
    unfold sign
    rw [he]
  have hst : ¬ index (x,true) < index (x,false) := by simp [index]
  simp only [oneBody,create,destroy,mul_apply_eq_comp,bit_apply,Bool.not_true,
    toggle_other ho,ha,hb,sign_toggle,hst,mem_A,mem_B,hs]
  simp [toggle,flipDown,ha,hb,← mul_assoc]

theorem raise_apply (f : Ket L) (c : Cfg L) : raise L f c =
    ∑ x, if x ∉ A c ∧ x ∉ B c then f (flipDown x c) else 0 := by
  simp only [raise_eq,LinearMap.sum_apply,Finset.sum_apply,raise_local]

theorem raise_diag (p q : Cfg L → ℝ)
    (h : ∀ x c, x ∉ A c → x ∉ B c → p (flipDown x c) = q c) :
    raise L * diag p = diag q * raise L := by
  refine LinearMap.ext fun f => funext fun c => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,diag_apply,raise_apply,raise_apply,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    rw [diag_apply,h x c hx.1 hx.2]
  · rw [smul_zero]

theorem raise_cut (u : Option ℝ) : raise L * cut L u = cut L u * raise L := by
  refine raise_diag _ _ fun _ _ ha hb => ?_
  simp only [flip_valid ha hb]

theorem raise_commutes (u : Option ℝ) : raise L * H L u = H L u * raise L := by
  have ho : raise L * diag (fun c => u.getD 0 * D c) =
      diag (fun c => u.getD 0 * D c) * raise L :=
    raise_diag _ _ fun _ _ _ hb => by rw [flip_D hb]
  have h := raise_cut (L:=L) u
  exact (show Commute (raise L) (cut L u) from h).mul_right
    ((show Commute (raise L) (T L) from raise_T).add_right ho) |>.mul_right h

theorem lower_commutes (u : Option ℝ) : lower L * H L u = H L u * lower L :=
  adj_raise.flip_comm (adj_H u) (raise_commutes u)

theorem Physical.raise (hf : Physical u f) : Physical u (raise L f) := by
  rw [← hf.cut_eq,← mul_apply_eq_comp,raise_cut,mul_apply_eq_comp]
  exact physical_cut _ _

theorem T_diagonal (hL : 4 ≤ L) (p : ℕ → ℝ) :
    T L * diag (fun c => p (B c).card) = diag (fun c => p (B c).card) * T L := by
  refine LinearMap.ext fun f => funext fun c => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,diag_apply,T_apply hL,T_apply hL]
  simp only [smul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  split
  · rename_i h
    rw [diag_apply,h.Bcard,mul_smul_comm]
  · rw [smul_zero]

omit [NeZero L] in
theorem diag_comm (p q : Cfg L → ℝ) : Commute (diag p) (diag q) := by
  refine LinearMap.ext fun f => funext fun c => ?_
  exact smul_comm (p c) (q c) (f c)

theorem diagonal_H (hL : 4 ≤ L) (u : Option ℝ) (p : ℕ → ℝ) :
    Commute (diag (fun c => p (B c).card)) (H L u) := by
  have ht : Commute (diag (fun c => p (B c).card)) (T L) := (T_diagonal hL p).symm
  exact ((diag_comm _ _).mul_right (ht.add_right (diag_comm _ _))).mul_right (diag_comm _ _)

theorem casimir_H (hL : 4 ≤ L) (u : Option ℝ) :
    casimir L * H L u = H L u * casimir L := by
  have hz : Commute (Sz L) (H L u) := diagonal_H hL u (fun m => sMax L - m)
  have hr : Commute (raise L) (H L u) := raise_commutes u
  have hl : Commute (lower L) (H L u) := lower_commutes u
  exact (hl.mul_left hr).add_left (hz.mul_left (hz.add_left (Commute.one_left _)))

theorem Spin.hop {S : ℝ} (hf : Spin S f) (hL : 4 ≤ L) (u : Option ℝ) :
    Spin S (H L u f) := by
  rw [Spin,← mul_apply_eq_comp,casimir_H hL u,mul_apply_eq_comp,hf,map_real]

theorem casimir_diag (p : ℕ → ℝ) :
    Commute (casimir L) (diag (fun c => p (B c).card)) := by
  let F := diag (L:=L) (fun c => p (B c).card)
  let G := diag (L:=L) (fun c => p ((B c).card + 1))
  have h : raise L * F = G * raise L := by
    refine raise_diag _ _ fun x c _ hb => ?_
    rw [flip_B,card_insert_of_notMem hb]
  have b : lower L * G = F * lower L := by
    refine LinearMap.ext fun f => pair_ext fun g => ?_
    rw [((adj_diag _).mul adj_raise).symm,← h,(adj_raise.mul (adj_diag _)).symm]
  have ht : Commute (lower L * raise L) F := by
    rw [Commute,SemiconjBy,mul_assoc,h,← mul_assoc,b,mul_assoc]
  have hz : Commute (Sz L) F := diag_comm _ _
  exact ht.add_left (hz.mul_left (hz.add_left (Commute.one_left _)))

end Hubbard
