module

public import FiniteU.Support

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

def θ (L : ℕ) : ℝ := Real.pi / width L
def stripEnergy (L : ℕ) := -(2 + 2 * Real.cos (θ L))
def coordinate (x : Site L) : ℝ := (x.1.val : ℝ) - offset x
def amp (r : ℝ) (x : Site L) : ℝ :=
  if strip x then Real.sin (θ L * coordinate x)
  else if x ∈ fixed L then 1 else -r

def neighbor (r : ℝ) (x a : Site L) : ℝ :=
  if tag (x+a) = tag x then amp r (x+a) else 0

variable {x y : Site L} {r v : ℝ}

omit [NeZero L] in
theorem angle_end (L : ℕ) : θ L * width L = Real.pi := by
  have h : 0 < width L := by unfold width; omega
  exact div_mul_cancel₀ _ (by positivity)

omit [NeZero L] in
theorem angle_pos (hL : 8 ≤ L) : 0 < Real.sin (θ L) := by
  have hh := (width_bounds hL).1
  have hp : (1:ℝ) < width L := by exact_mod_cast hh
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold θ; positivity
  exact div_lt_self Real.pi_pos hp

theorem amp_first (r : ℝ) (hL : 8 ≤ L) : amp r (first L) ≠ 0 := by
  have hx := (ref_strips hL).1
  rw [amp,ite_eq_left hx,coordinate,offset,first_col hL,ite_eq_left (width_bounds hL).1]
  simpa using (angle_pos hL).ne'

theorem amp_second (r : ℝ) (hL : 8 ≤ L) : amp r (second L) ≠ 0 := by
  have hx := (ref_strips hL).2.1
  rw [amp,ite_eq_left hx,coordinate,offset,second_col hL,ite_eq_right (by omega)]
  push_cast
  rw [add_sub_cancel_left,mul_one]
  exact (angle_pos hL).ne'

theorem amp_ref (r : ℝ) (hL : 8 ≤ L) (x : Site L) (hx : x ∈ reference L) : amp r x ≠ 0 := by
  simp only [reference,mem_insert] at hx
  rcases hx with rfl|rfl|h
  · exact amp_first r hL
  · exact amp_second r hL
  · rw [amp,ite_eq_right (mem_fixed.mp h).1,ite_eq_left h]; norm_num

theorem amp_strip (hx : strip x) (h : tag y = tag x) (r : ℝ) :
    amp r y = Real.sin (θ L * ((y.1.val:ℝ) - offset x)) := by
  rw [amp,ite_eq_left ((same_strip h).mpr hx),coordinate,← same_offset hx h.symm]

theorem plus_wave (hL : 8 ≤ L) (hx : strip x) (r : ℝ) :
    neighbor r x right = Real.sin (θ L * coordinate x + θ L) := by
  have h₁ := in_strip hx
  have h₂ := width_bounds hL
  have hv : (x + right).1.val = x.1.val + 1 :=
    plus_one (a:=x.1) (by unfold strip at hx; omega)
  unfold neighbor
  split
  · rename_i he
    rw [amp_strip hx he,hv,coordinate]
    push_cast
    congr 1
    ring
  · rename_i he
    rw [strip_tag hx,hv] at he
    have hd : coordinate x + 1 = width L := by
      have hn : x.1.val + 1 = offset x + width L := by omega
      unfold coordinate
      have ht : (x.1.val:ℝ)+1 = (offset x:ℝ) + width L := by exact_mod_cast hn
      linarith only [ht]
    have ht : θ L * coordinate x + θ L = Real.pi := by
      linear_combination (θ L) * hd + angle_end L
    rw [ht,Real.sin_pi]

theorem minus_wave (hx : strip x) (hn : amp r x ≠ 0) :
    neighbor r x (-right) = Real.sin (θ L * coordinate x - θ L) := by
  have h₁ := in_strip hx
  have h₂ : offset x < x.1.val := by
    by_contra! he
    have hh := le_antisymm he h₁.1
    simp [amp,hx,coordinate,hh] at hn
  have hv : (x + -right).1.val + 1 = x.1.val := minus_one (a:=x.1) (by omega)
  have ht : tag (x + -right) = tag x := (strip_tag hx _).mpr (by omega)
  rw [neighbor,ite_eq_left ht,amp_strip hx ht,coordinate,hv.symm]
  push_cast
  congr 1
  ring

theorem vertical (hx : strip x) {a : Site L} (ha : a.1 = 0) (r : ℝ) :
    neighbor r x a = amp r x := by
  have h : (x+a).1 = x.1 := by simp [ha]
  have ht : tag (x+a) = tag x := (strip_tag hx _).mpr (by rw [h]; exact in_strip hx)
  rw [neighbor,ite_eq_left ht,amp_strip hx ht,h,amp,ite_eq_left hx,coordinate]

omit [NeZero L] in
theorem four_sum (hL : 4 ≤ L) (F : Site L → ℝ) :
    (∑ a ∈ shifts, F a) = (F right + F (-right)) + (F up + F (-up)) := by
  exact_mod_cast (shifts_eq hL (fun a => (F a:ℂ)))

theorem band_wave (hL : 8 ≤ L) (hx : strip x) (hn : amp r x ≠ 0) :
    polarity x * (∑ a ∈ shifts, neighbor r x a) = stripEnergy L * amp r x := by
  rw [four_sum (by omega),plus_wave hL hx,minus_wave hx hn,vertical hx (a:=up) rfl,
    vertical hx (a:=-up) (by simp [up]),polarity,ite_eq_left hx,stripEnergy,
    amp,ite_eq_left hx,Real.sin_add,Real.sin_sub]
  ring

theorem dimer_wave (hL : 8 ≤ L) (ev : Even L) (hx : ¬ strip x)
    (hr : (v+r)*r = 1) :
    polarity x * (∑ a ∈ shifts, neighbor r x a) =
      (-(v+r) + v * flag (x ∈ fixed L)) * amp r x := by
  have hh := mate_info ev hx
  have hz (a : Site L) (ha : a ∈ shifts) (hne : a ≠ mateStep x) : neighbor r x a = 0 := by
    unfold neighbor
    exact ite_eq_right fun he => hne (mate_unique ev hx a (step_ne (by omega) ha x) he)
  rw [sum_eq_single (mateStep x) hz (fun h => (h hh.1).elim),neighbor,ite_eq_left hh.2.1]
  have hy := mt (same_strip hh.2.1).mp hx
  simp only [polarity,amp,hx,hy,ite_false,flag,mem_fixed,not_false_eq_true,true_and,hh.2.2]
  by_cases he : x.2.val % 2 = 0
  · simp [he]
    linarith only [hr]
  · have h₁ : x.2.val % 2 = 1 := by omega
    simp [h₁]

end Trial
end Hubbard
