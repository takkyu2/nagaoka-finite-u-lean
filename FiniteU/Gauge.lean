module

public import FiniteU.Numbers

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

/-- The staggered phase in the reference-vacuum basis. -/
def color (x : Site L) : ℝ := (-1)^(x.1.val + x.2.val)
def shade (c : Cfg L) : ℝ := ∏ i ∈ c, color i.1
def gauge (L : ℕ) : Op L := diag shade

omit [NeZero L] in
theorem color_sq (x : Site L) : color x * color x = 1 := by
  unfold color
  rw [← sq,← pow_mul,mul_comm,pow_mul]
  simp

theorem parity_next (hL : 4 ≤ L) (ev : Even L) (z : ZMod L) :
    (-1:ℝ)^(z+1).val = -(-1:ℝ)^z.val := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  rw [ZMod.val_add,ZMod.val_one,← mul_neg_one ((-1:ℝ)^z.val),← pow_succ]
  by_cases he : z.val + 1 < L
  · rw [Nat.mod_eq_of_lt he]
  · rw [show z.val+1 = L by have := z.val_lt; omega,Nat.mod_self,ev.neg_one_pow,pow_zero]

theorem parity_prev (hL : 4 ≤ L) (ev : Even L) (z : ZMod L) :
    (-1:ℝ)^(z + -1).val = -(-1:ℝ)^z.val := by
  have h := parity_next hL ev (z + -1)
  rw [neg_add_cancel_right] at h
  rw [h,neg_neg]

theorem color_step (hL : 4 ≤ L) (ev : Even L) {a : Site L} (ha : a ∈ shifts) (x : Site L) :
    color (x+a) = -color x := by
  simp only [shifts,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp [color,right,up,pow_add,parity_next hL ev,parity_prev hL ev]

omit [NeZero L] in
theorem shade_sq (c : Cfg L) : shade c * shade c = 1 := by
  simp only [shade,← prod_mul_distrib,color_sq,prod_const_one]

theorem shade_jump (hL : 4 ≤ L) (ev : Even L) {a : Site L} (ha : a ∈ shifts)
    {s : Bool} {x : Site L} {c : Cfg L} (hm : Move s x (x+a) c) :
    shade (jump s x (x+a) c) = -shade c := by
  rw [hm.jump_eq,shade,prod_insert (by simp [hm.2])]
  change color (x+a) * _ = _
  rw [color_step hL ev ha,neg_mul]
  exact congrArg Neg.neg (mul_prod_erase c (fun i => color i.1) hm.1)

omit [NeZero L] in
theorem gauge_twice (f : Ket L) : gauge L (gauge L f) = f := by
  funext c
  rw [gauge,diag_apply,diag_apply,smul_smul,shade_sq,one_smul]

theorem gauge_mass (f : Ket L) : mass (gauge L f) = mass f := by
  rw [← pair_self,gauge,adj_diag]
  change pair f (gauge L (gauge L f)) = _
  rw [gauge_twice,pair_self]

theorem gauge_spin : casimir L * gauge L = gauge L * casimir L := by
  have hr : Commute (raise L) (gauge L) := by
    refine raise_diag _ _ fun x c ha hb => ?_
    rw [mem_A] at ha
    rw [mem_B] at hb
    simp [shade,flipDown,prod_insert,ha,hb,← mul_assoc,color_sq]
  have hl : Commute (lower L) (gauge L) := adj_raise.flip_comm (adj_diag _) hr
  have hz : Commute (Sz L) (gauge L) := diag_comm _ _
  exact (hl.mul_left hr).add_left (hz.mul_left (hz.add_left (Commute.one_left _)))

theorem gauge_T (hL : 4 ≤ L) (ev : Even L) (f : Ket L) :
    T L (gauge L f) = -(gauge L (T L f)) := by
  funext c
  rw [T_apply hL,Pi.neg_apply,gauge,diag_apply,T_apply hL]
  simp only [smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  split
  · rename_i hm
    rw [diag_apply,shade_jump hL ev ha hm,mul_smul_comm,neg_smul]
  · simp

def Hminus (L : ℕ) [NeZero L] (u : Option ℝ) : Op L :=
  cut L u * (-T L + diag (fun c => u.getD 0 * D c)) * cut L u

theorem gauge_H (hL : 4 ≤ L) (ev : Even L) (u : Option ℝ) (f : Ket L) :
    H L u (gauge L f) =
      gauge L (Hminus L u f) := by
  have he (p : Cfg L → ℝ) (g : Ket L) : diag p (gauge L g) = gauge L (diag p g) :=
    DFunLike.congr_fun (diag_comm p shade).eq g
  simp only [H,Hminus,cut,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.neg_apply,he,
    gauge_T hL ev,map_add,map_neg]

end Hubbard
