module

public import FiniteU.Strings

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

variable {x y z : Site L} {b : Finset (Site L)} {c : Cfg L} {f : Ket L}

def fromHole (x z : Site L) (f : Ket L) (c : Cfg L) :=
  edge true x z f c + edge false z x f c

theorem T_holes (hL : 4 ≤ L) (f : Ket L) (c : Cfg L) :
    T L f c = ∑ a ∈ shifts, ∑ x, fromHole x (x+a) f c := by
  rw [T_edges hL]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  simp only [Fintype.sum_bool,fromHole,sum_add_distrib]
  rw [sum_reverse (fun x y : Site L => edge false x y f c)]

theorem jump_up_pack (h : Nagaoka.Legal x y b) (hm : Move true x z (pack x y b)) :
    jump true x z (pack x y b) = pack z y b := by
  apply cfg_ext
  · have he : A (jump true x z (pack x y b)) =
        insert z ((A (pack x y b)).erase x) := hm.sites_eq
    rw [he,A_pack,A_pack,erase_insert (by simp [h.1,h.2.1])]
  · exact (show B (jump true x z (pack x y b)) = B (pack x y b) from hm.other_eq).trans
      ((B_pack _ _ _).trans (B_pack _ _ _).symm)

theorem jump_down_pack (h : Nagaoka.Legal x y b) (hz : z ∈ b)
    (hm : Move false z x (pack x y b)) :
    jump false z x (pack x y b) = pack z y (Nagaoka.exchange x z b) := by
  apply cfg_ext
  · have he : A (jump false z x (pack x y b)) = A (pack x y b) := hm.other_eq
    rw [he,A_pack,A_pack,Nagaoka.swap_down h.2.1 hz,insert_comm y x,insert_comm z x,
      insert_comm z y,insert_erase hz]
  · change sites _ false = _
    rw [hm.sites_eq,← show B (pack x y b) = sites (pack x y b) false from rfl,
      B_pack,B_pack,Nagaoka.swap_down h.2.1 hz]

theorem hole_term (h : Nagaoka.Legal x y b) (hzx : x ≠ z) (f : Ket L) :
    orient x y * fromHole x z f (pack x y b) =
      - pull f z y (Nagaoka.exchange x z b) := by
  rw [fromHole,edge_apply true hzx,edge_apply false hzx.symm]
  have hu : Move true x z (pack x y b) ↔ z ≠ y ∧ z ∉ b := by
    simp only [Move,← mem_A,A_pack,mem_insert,not_or]
    simp [Ne.symm hzx]
  have hd : Move false z x (pack x y b) ↔ z ∈ b := by
    simp only [Move,← mem_B,B_pack,h.2.1,not_false_eq_true,and_true]
  by_cases he : z = y
  · subst z
    simp only [show ¬ Move true x y (pack x y b) from fun h => (hu.mp h).1 rfl,
      mt hd.mp h.2.2,ite_false,add_zero,mul_zero,(pull_phys f).collision,neg_zero]
  rw [pull,ite_eq_left (h.move he)]
  by_cases hz : z ∈ b
  · have hm := hd.mpr hz
    rw [ite_eq_left hm,ite_eq_right (show ¬Move true x z (pack x y b) from fun h => (hu.mp h).2 hz),
      zero_add,← mul_assoc,coeff_hole_down h hz,jump_down_pack h hz hm,neg_mul]
  · have hm := hu.mpr ⟨he,hz⟩
    rw [ite_eq_right (mt hd.mp hz),ite_eq_left hm,add_zero,← mul_assoc,coeff_hole_up h hz,
      jump_up_pack h hm,Nagaoka.exchange_up h.2.1 hz,neg_mul]

theorem nonhole_term (hp : Physical none f) (hc : Valid none c) (hx : x ∉ holes c)
    (hxz : x ≠ z) : fromHole x z f c = 0 := by
  have he : x ∈ A c ↔ x ∈ B c := by
    simp only [holes,mem_sdiff,not_and,not_not] at hx
    exact ⟨hx,fun h => D_zero.mp (hc.2 rfl) h⟩
  have hb := D_zero.mp (hc.2 rfl)
  rw [fromHole,edge_apply true hxz,edge_apply false hxz.symm]
  have showUp (h : Move true x z c) : ¬ Valid none (jump true x z c) := by
    intro hv
    have hx' := he.mp (mem_A.mpr h.1)
    have hz' := mt (fun h => mem_A.mp (hb (mem_B.mpr h))) h.2
    have hd := h.delta
    simp only [hv.2 rfl,hc.2 rfl,Bool.not_true,mem_B.mp hx',hz',ite_true,ite_false] at hd
    omega
  have showDown (h : Move false z x c) : ¬ Valid none (jump false z x c) := by
    intro hv
    have hz' := mem_A.mp (hb (mem_B.mpr h.1))
    have hx' := mt (fun h => mem_B.mp (he.mp (mem_A.mpr h))) h.2
    have hd := h.delta
    simp only [hv.2 rfl,hc.2 rfl,Bool.not_false,hz',hx',ite_true,ite_false] at hd
    omega
  split_ifs with h k k
  · rw [hp _ (showUp h),hp _ (showDown k),mul_zero,mul_zero,add_zero]
  · rw [hp _ (showUp h),mul_zero,add_zero]
  · rw [hp _ (showDown k),mul_zero,add_zero]
  · rw [add_zero]

theorem two_sites {M : Type} [AddCommMonoid M] (h : x ≠ y) (F : Site L → M)
    (hz : ∀ z, z ∉ ({x,y} : Finset (Site L)) → F z = 0) :
    ∑ z, F z = F x + F y := by
  rw [← sum_subset (subset_univ ({x,y} : Finset _)) (fun z _ => hz z),
      sum_insert (by simp [h]),sum_singleton]

theorem T_packed (hL : 4 ≤ L) (hp : Physical none f) (h : Nagaoka.Legal x y b) :
    orient x y * T L f (pack x y b) =
      ∑ a ∈ shifts, (Nagaoka.shift a (pull f) y x b - Nagaoka.shift a (pull f) x y b) := by
  rw [T_holes hL,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hz (z : Site L) (h' : z ∉ ({x,y} : Finset _)) :
      fromHole z (z+a) f (pack x y b) = 0 :=
    nonhole_term hp (valid_pack h _) (by rwa [holes_pack h]) (step_ne hL ha z)
  rw [two_sites h.1 _ hz,mul_add,hole_term h (step_ne hL ha x)]
  have ht := hole_term h.symm (step_ne hL ha y) f
  rw [orient_flip h.1,pack_swap x y,neg_mul,neg_inj] at ht
  rw [ht,Nagaoka.shift,Nagaoka.shift,sub_eq_add_neg,add_comm]

theorem pull_H (hL : 4 ≤ L) (hp : Physical none f) :
    pull (H L none f) = Nagaoka.H (pull f) := by
  funext x y b
  by_cases h : Nagaoka.Legal x y b
  · rw [Nagaoka.H_antisymm (pull_phys f) h,pull,ite_eq_left h,H_apply hp (valid_pack h _),
      D_pack,Nat.cast_zero,mul_zero,zero_smul,add_zero,T_packed hL hp h,sum_sub_distrib,
      shifts_eq hL,shifts_eq hL]
    rfl
  · rw [Nagaoka.H_blocked _ h,pull,ite_eq_right h]

theorem pull_energy (hL : 4 ≤ L) (hp : Physical none f) :
    Nagaoka.energy (pull f) = 2 * energy none f := by
  rw [Nagaoka.energy,← pull_H hL hp,pull_pair hp,energy]

end Hubbard
