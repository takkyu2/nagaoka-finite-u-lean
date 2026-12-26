module

public import FiniteU.Degree

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def proj (f : Ket L) : Ket L := fun c => if D c = 0 then f c else 0

theorem Physical.proj {u : Option ℝ} {f : Ket L} (hp : Physical u f) :
    Physical none (proj f) := by
  intro c h
  rw [Hubbard.proj]
  split
  · rename_i he
    exact hp c (fun hc => h ⟨hc.1, fun _ => he⟩)
  · rfl

theorem Weight.proj {m : ℕ} {f : Ket L} (hw : Weight m f) : Weight m (proj f) := by
  intro c h
  simp [Hubbard.proj,hw c h]

theorem young {a b : ℂ} {r : ℝ} (hr : 0 < r) :
    0 ≤ 2 * (b * conj a).re + r * normSq a + r⁻¹ * normSq b := by
  have h := normSq_nonneg (b + (r:ℂ) * a)
  rw [normSq_add,normSq_mul,normSq_ofReal,map_mul,conj_ofReal,mul_left_comm b,
    re_ofReal_mul] at h
  apply nonneg_of_mul_nonneg_left _ hr
  rw [add_mul,add_mul,mul_assoc r⁻¹, mul_comm (normSq b),← mul_assoc r⁻¹,inv_mul_cancel₀ hr.ne']
  linarith only [h]

theorem rate_pair {q : ℝ} (hq : 0 < q) {c d : Cfg L} (h : ¬ (D c = 0 ∧ D d = 0)) :
    0 < rate q c d ∧ rate q d c = (rate q c d)⁻¹ := by
  rcases lt_trichotomy (D c) (D d) with he|he|he
  · simp [rate,he,he.not_gt,hq]
  · have hc : D c ≠ 0 := by omega
    simp [rate,keep,← he,hc]
  · simp [rate,he,he.not_gt,hq]

def err (q : ℝ) (s : Bool) (x y : Site L) (f : Ket L) (c : Cfg L) : ℝ :=
  (edge s x y f c * conj (f c)).re -
  (edge s x y (proj f) c * conj (proj f c)).re +
    charge q s x y c * normSq (f c)

theorem edge_pair {q : ℝ} (hq : 0 < q) (s : Bool) {x y : Site L} (h : x ≠ y)
    (f : Ket L) (c : Cfg L) :
    0 ≤ 2 * ((edge s x y f c * conj (f c)).re -
      (edge s x y (proj f) c * conj (proj f c)).re) +
      charge q s x y c * normSq (f c) +
      charge q s y x (jump s x y c) * normSq (f (jump s x y c)) := by
  rw [edge_apply s h,edge_apply s h,charge,charge]
  by_cases hm : Move s x y c
  · rw [ite_eq_left hm,ite_eq_left hm,ite_eq_left hm,ite_eq_left hm.back,jump_back]
    by_cases hp : D c = 0 ∧ D (jump s x y c) = 0
    · simp [proj,hp.1,hp.2,rate,keep]
    have hr := rate_pair hq hp
    have hz : (coeff s x y c * proj f (jump s x y c) * conj (proj f c)).re = 0 := by
      by_cases hc : D c = 0
      · simp [proj,show D (jump s x y c) ≠ 0 from fun h => hp ⟨hc,h⟩]
      · simp [proj,hc]
    rw [hz,sub_zero,hr.2]
    simpa only [normSq_mul,coeff_norm,one_mul] using
      (young (a:=f c) (b:=coeff s x y c * f (jump s x y c)) hr.1)
  · have hn := mt (move_iff s x y c).mpr hm
    simp [hm,hn]

theorem paired_nonneg {q : ℝ} (hq : 0 < q) (s : Bool) {x y : Site L} (h : x ≠ y)
    (f : Ket L) : 0 ≤ (∑ c, err q s x y f c) + ∑ c, err q s y x f c := by
  rw [← Equiv.sum_comp (jumpEquiv s x y) (err q s y x f),← sum_add_distrib]
  refine sum_nonneg fun c _ => ?_
  change 0 ≤ err q s x y f c + err q s y x f (jump s x y c)
  have h₁ := edge_pair hq s h f c
  have h₂ := edge_pair hq s h.symm f (jump s x y c)
  rw [jump_back] at h₂
  unfold err
  linarith only [h₁,h₂]

theorem err_nonneg (hL : 4 ≤ L) {q : ℝ} (hq : 0 < q) (f : Ket L) :
    0 ≤ ∑ a ∈ shifts, ∑ x, ∑ s : Bool, ∑ c, err q s x (x+a) f c := by
  let F := fun x y : Site L => ∑ s : Bool, ∑ c, err q s x y f c
  have hp : 0 ≤ ∑ a ∈ shifts, ∑ x, (F x (x+a) + F (x+a) x) := by
    refine sum_nonneg fun a ha => sum_nonneg fun x _ => ?_
    rw [show F x (x+a) + F (x+a) x = ∑ s : Bool,
      ((∑ c, err q s x (x+a) f c) + ∑ c, err q s (x+a) x f c) from sum_add_distrib.symm]
    exact sum_nonneg fun s _ => paired_nonneg hq s (step_ne hL ha x) f
  simp only [sum_add_distrib] at hp
  rw [← sum_reverse F] at hp
  exact nonneg_of_mul_nonneg_left (by rw [mul_two]; exact hp) (by norm_num : (0:ℝ)<2)

theorem row_sum (q : ℝ) (f : Ket L) :
    (∑ a ∈ shifts, ∑ x, ∑ s : Bool, ∑ c, charge q s x (x+a) c * normSq (f c)) =
      ∑ c, row q c * normSq (f c) := by
  simp only [row,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem kinetic_compare (hL : 4 ≤ L) {q : ℝ} (hq : 0 < q) (f : Ket L) :
    pair (T L (proj f)) (proj f) ≤ pair (T L f) f + ∑ c, row q c * normSq (f c) := by
  have he := err_nonneg hL hq f
  unfold err at he
  simp only [sum_add_distrib,sum_sub_distrib,row_sum] at he
  rw [T_edges hL]
  simp only [LinearMap.sum_apply,pair_sum]
  unfold pair
  linarith only [he]

end Hubbard
