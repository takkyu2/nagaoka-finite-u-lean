module

public import FiniteU.Orbitals

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

/-- One up vacancy in each region, weighted by its own orbital. -/
def ψ (L : ℕ) [NeZero L] (r : ℝ) : Ket L := fun c =>
  if Support c then ((∏ x ∈ A c, amp r x : ℝ) : ℂ) else 0

def rest (r : ℝ) (c : Cfg L) (x : Site L) : ℝ := ∏ z ∈ (A c).erase x, amp r z

variable {c : Cfg L} {x y : Site L} {r v : ℝ}

theorem physical (L : ℕ) [NeZero L] (r v : ℝ) : Physical (some v) (ψ L r) := by
  intro c h
  exact ite_eq_right fun hs => h (hs.valid v)

theorem nonzero (hL : 8 ≤ L) (r : ℝ) : ψ L r ≠ 0 := by
  intro h
  have he := congrFun h (config (reference L) (fixed L))
  rw [ψ,ite_eq_left (ref_support hL),A_config,Pi.zero_apply,ofReal_eq_zero] at he
  exact (prod_ne_zero_iff.mpr (amp_ref r hL)) he

theorem support_of_ne (hn : ψ L r c ≠ 0) : Support c := by
  by_contra h
  exact hn (ite_eq_right h)

theorem amp_ne (hn : ψ L r c ≠ 0) (hx : x ∈ A c) : amp r x ≠ 0 := by
  have hh := support_of_ne hn
  rw [ψ,ite_eq_left hh,Ne,ofReal_eq_zero] at hn
  exact prod_ne_zero_iff.mp hn x hx

theorem factor (h : Support c) (hx : x ∈ A c) (r : ℝ) :
    ψ L r c = ((amp r x * rest r c x : ℝ) : ℂ) := by
  rw [ψ,ite_eq_left h,rest,mul_prod_erase _ _ hx]

theorem down_zero (h : Support c) (hxy : x ≠ y) (r : ℝ) :
    edge false x y (ψ L r) c = 0 := by
  rw [edge_apply _ hxy]
  split
  · rename_i hm
    rw [ψ,ite_eq_right (h.down hm),mul_zero]
  · rfl

theorem up_zero (hx : x ∉ A c) (hxy : x ≠ y) (r : ℝ) :
    edge true x y (ψ L r) c = 0 := by
  rw [edge_apply _ hxy,ite_eq_right (fun h => hx (mem_A.mpr h.1))]

theorem up_step (hL : 8 ≤ L) (h : Support c) (hx : x ∈ A c)
    {a : Site L} (ha : a ∈ shifts) (r : ℝ) :
    edge true x (x+a) (ψ L r) c =
      ((polarity x * neighbor r x a * rest r c x : ℝ) : ℂ) := by
  have hxy := step_ne (by omega) ha x
  rw [edge_apply _ hxy,neighbor]
  by_cases ht : tag (x+a) = tag x
  · have hm : Move true x (x+a) c := ⟨mem_A.mp hx,fun hy =>
      hxy (h.uniq hL hx (mem_A.mpr hy) ht.symm)⟩
    rw [ite_eq_left hm,ite_eq_left ht,h.coeff hL hm ht,ψ,
      ite_eq_left ((h.up_iff hL hm).mpr ht),Move_A hm,
      prod_insert (by simp only [mem_erase,mem_A,hm.2,and_false,not_false_eq_true]),rest]
    push_cast
    rw [mul_assoc]
  · rw [ite_eq_right ht,mul_zero,zero_mul,ofReal_zero]
    split
    · rename_i hm
      rw [ψ,ite_eq_right (mt (h.up_iff hL hm).mp ht),mul_zero]
    · rfl

def labelEnergy (L : ℕ) (v r : ℝ) (t : Label) : ℝ :=
  match t with
  | .inl _ => stripEnergy L
  | .inr _ => -(v+r)

def part (v r : ℝ) (x : Site L) : ℝ :=
  labelEnergy L v r (tag x) + v * flag (x ∈ fixed L)

theorem local_wave (hL : 8 ≤ L) (ev : Even L) (hr : (v+r)*r = 1)
    (hn : amp r x ≠ 0) :
    polarity x * (∑ a ∈ shifts, neighbor r x a) = part v r x * amp r x := by
  unfold part
  by_cases hx : strip x
  · rw [band_wave hL hx hn]
    have hm : x ∉ fixed L := fun h => (mem_fixed.mp h).1 hx
    unfold tag
    have ht : x.1.val < 2*width L := hx
    rw [ite_eq_left ht]
    split <;> simp only [labelEnergy,flag,hm,ite_false,mul_zero,add_zero]
  · rw [dimer_wave hL ev hx hr]
    have h' : ¬ x.1.val < 2*width L := hx
    rw [tag,ite_eq_right (by omega : ¬ x.1.val < width L),ite_eq_right h',labelEnergy]

theorem local_action (hL : 8 ≤ L) (ev : Even L) (hr : (v+r)*r = 1)
    (hn : ψ L r c ≠ 0) (hx : x ∈ A c) :
    (∑ a ∈ shifts, edge true x (x+a) (ψ L r) c) =
      (part v r x : ℂ) * ψ L r c := by
  have h := support_of_ne hn
  rw [sum_congr rfl (fun a ha => up_step hL h hx ha r),← Complex.ofReal_sum,← sum_mul,
    ← mul_sum,local_wave hL ev hr (amp_ne hn hx),factor h hx,mul_assoc]
  push_cast
  rfl

theorem T_action (hL : 8 ≤ L) (ev : Even L) (hr : (v+r)*r = 1)
    (hn : ψ L r c ≠ 0) : T L (ψ L r) c = ((∑ x ∈ A c, part v r x : ℝ) : ℂ) * ψ L r c := by
  have h := support_of_ne hn
  rw [T_edges (by omega)]
  simp only [LinearMap.sum_apply,Finset.sum_apply,Fintype.sum_bool,LinearMap.add_apply,Pi.add_apply]
  rw [sum_comm,Complex.ofReal_sum,sum_mul]
  rw [← sum_subset (subset_univ (A c)) (fun x _ hx => sum_eq_zero (fun a ha => by
    rw [down_zero h (step_ne (by omega) ha x),up_zero hx (step_ne (by omega) ha x),add_zero]))]
  refine sum_congr rfl fun x hx => ?_
  rw [← local_action hL ev hr hn hx]
  exact sum_congr rfl fun a ha => by rw [down_zero h (step_ne (by omega) ha x),add_zero]

end Trial
end Hubbard
