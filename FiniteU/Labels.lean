module

public import FiniteU.Geometry

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

def first (L : ℕ) : Site L := (1,0)
def second (L : ℕ) : Site L := (↑(width L + 1 : ℕ),0)
def reference (L : ℕ) [NeZero L] := insert (first L) (insert (second L) (fixed L))
def labels (L : ℕ) [NeZero L] := (reference L).image tag

omit [NeZero L] in
theorem width_bounds (hL : 8 ≤ L) : 1 < width L ∧ 2 * width L < L ∧
    2*L ≤ 8*(L-2*width L) := by
  unfold width
  omega

omit [NeZero L] in
theorem first_col (hL : 8 ≤ L) : (first L).1.val = 1 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  exact ZMod.val_one _

omit [NeZero L] in
theorem second_col (hL : 8 ≤ L) : (second L).1.val = width L + 1 := by
  have hh := width_bounds hL
  exact ZMod.val_natCast_of_lt (by omega)

omit [NeZero L] in
theorem ref_strips (hL : 8 ≤ L) :
    strip (first L) ∧ strip (second L) ∧ tag (first L) ≠ tag (second L) := by
  have hh := width_bounds hL
  unfold strip tag
  rw [first_col hL,second_col hL]
  split_ifs <;> simp <;> omega

theorem ref_ne (hL : 8 ≤ L) :
    first L ∉ fixed L ∧ second L ∉ fixed L ∧ first L ≠ second L := by
  have hh := ref_strips hL
  exact ⟨fun h => (mem_fixed.mp h).1 hh.1,fun h => (mem_fixed.mp h).1 hh.2.1,
    fun h => hh.2.2 (congrArg tag h)⟩

theorem ref_card (hL : 8 ≤ L) : (reference L).card = (fixed L).card + 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := ref_ne hL
  rw [reference,card_insert_of_notMem (by simp [h₃,h₁]),card_insert_of_notMem h₂]

theorem ref_inj (hL : 8 ≤ L) : Set.InjOn tag (reference L : Set (Site L)) := by
  have h : ∀ x ∈ fixed L, ¬ strip x := fun _ hx => (mem_fixed.mp hx).1
  have ht := ref_strips hL
  intro x hx y hy he
  simp only [mem_coe,reference,mem_insert] at hx hy
  have hs := same_strip he
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · rfl
  · exact (ht.2.2 he).elim
  · exact (h _ hy (hs.mp ht.1)).elim
  · exact (ht.2.2 he.symm).elim
  · rfl
  · exact (h _ hy (hs.mp ht.2.1)).elim
  · exact (h _ hx (hs.mpr ht.1)).elim
  · exact (h _ hx (hs.mpr ht.2.1)).elim
  obtain ⟨h₁,h₂⟩ := (dimer_tag (h _ hy) x).mp he
  have ha := (mem_fixed.mp hx).2
  have hb := (mem_fixed.mp hy).2
  exact Prod.ext (ZMod.val_injective L h₁) (ZMod.val_injective L (by omega))

theorem labels_card (hL : 8 ≤ L) : (labels L).card = (fixed L).card + 2 := by
  rw [labels,card_image_of_injOn (ref_inj hL),ref_card hL]

/-- Count only complete dimers. -/
theorem dimer_count (hL : 8 ≤ L) (ev : Even L) : (L:ℝ)^2 / 8 ≤ (fixed L).card := by
  let t := Ico (2*width L) L ×ˢ range (L/2)
  let pick : ℕ × ℕ → Site L := fun p => (↑p.1,↑(2*p.2+1 : ℕ))
  have hv (p : ℕ × ℕ) (hp : p ∈ t) : (pick p).1.val = p.1 ∧ (pick p).2.val = 2*p.2+1 := by
    simp only [t,mem_product,mem_Ico,mem_range] at hp
    exact ⟨ZMod.val_natCast_of_lt hp.1.2,ZMod.val_natCast_of_lt (by omega)⟩
  have hc : t.card ≤ (fixed L).card := by
    refine card_le_card_of_injOn pick (fun p hp => ?_) (fun p hp q hq he => ?_)
    · rw [mem_coe,mem_fixed,strip,(hv _ hp).1,(hv _ hp).2]
      simp only [mem_coe,t,mem_product,mem_Ico,mem_range] at hp
      omega
    · have hp' := hv p hp
      rw [he,(hv _ hq).1,(hv _ hq).2] at hp'
      exact Prod.ext hp'.1.symm (by omega)
  rw [show t.card = (L-2*width L)*(L/2) by simp [t]] at hc
  have hb := (width_bounds hL).2.2
  have hd : L^2 ≤ 8*(fixed L).card := by
    have he := Nat.mul_le_mul_right (L/2) hb
    have hu : 2*(L/2) = L := Nat.two_mul_div_two_of_even ev
    calc
      L^2 = 2*L*(L/2) := by rw [mul_comm 2 L,mul_assoc,hu,sq]
      _ ≤ _ := he
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 8 hc
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  rw [mul_comm]
  exact_mod_cast hd

end Trial
end Hubbard
