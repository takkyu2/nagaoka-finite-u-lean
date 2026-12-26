module

public import FiniteU.Singlets

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Singlet

def state (p : Finset (Site L)) (g : Texture L) : Ket L := fun c =>
  if Valid none c ∧ holes c = p then g (B c) else 0

variable {p : Finset (Site L)} {g : Texture L} {m : ℕ}

theorem supported (p : Finset (Site L)) (g : Texture L) : Physical none (state p g) :=
  fun _ h => ite_eq_right fun he => h he.1

theorem count (hg : In (univ \ p) m g) : Weight m (state p g) := by
  intro c h
  have he : g (B c) = 0 := by
    by_contra hn
    exact h (hg _ hn).2
  simp [state,he]

theorem flip_holes {x : Site L} {c : Cfg L} (hx : x ∉ A c) :
    holes (flipDown x c) = holes c := by
  rw [holes,flip_A,flip_B,holes]
  ext z
  by_cases hz : z = x
  · subst z; simp only [mem_sdiff,mem_insert,hx]; tauto
  · simp only [mem_sdiff,mem_insert,hz,false_or]

theorem highest (hg : In (univ \ p) m g) (hr : R g = 0) : raise L (state p g) = 0 := by
  funext c
  rw [raise_apply,Pi.zero_apply]
  by_cases hc : Valid none c ∧ holes c = p
  · have he := congrFun hr (B c)
    rw [R,Pi.zero_apply] at he
    refine Eq.trans (sum_congr rfl fun x _ => ?_) he
    by_cases hb : x ∈ B c
    · simp only [hb,not_true_eq_false,and_false,ite_false,ite_true]
    by_cases ha : x ∈ A c
    · have hx : x ∈ p := hc.2 ▸ (show x ∈ holes c from mem_sdiff.mpr ⟨ha,hb⟩)
      have hz : g (insert x (B c)) = 0 := by
        by_contra hn
        exact (mem_sdiff.mp ((hg _ hn).1 (mem_insert_self x _))).2 hx
      simp only [ha,hb,not_true_eq_false,false_and,ite_false,hz]
    · simp only [ha,hb,not_false_eq_true,and_self,ite_true,ite_false,state,flip_valid ha hb,
        flip_holes ha,hc.1,hc.2,flip_B]
  · refine sum_eq_zero fun x _ => ?_
    split
    · rename_i hx
      simp only [state,flip_valid hx.1 hx.2,flip_holes hx.1,hc,ite_false]
    · rfl

theorem witness (u : Option ℝ) (hm : 2*m+2 ≤ L^2) :
    (sector L u (sMax L - m)).Nonempty := by
  have hv : 1 < (univ : Finset (Site L)).card := by rw [card_univ,vol]; omega
  obtain ⟨x,_,y,_,hxy⟩ := one_lt_card.mp hv
  let p : Finset (Site L) := {x,y}
  have hc : 2*m ≤ (univ \ p).card := by
    rw [card_sdiff_of_subset (subset_univ p),card_univ,vol,show p.card = 2 by simp [p,hxy]]
    omega
  obtain ⟨g,hg,⟨b,hb⟩,hr⟩ := build _ _ hc
  have hl : Nagaoka.Legal x y b := by
    refine ⟨hxy,fun h => ?_,fun h => ?_⟩
    · exact (mem_sdiff.mp ((hg b hb).1 h)).2 (by simp [p])
    · exact (mem_sdiff.mp ((hg b hb).1 h)).2 (by simp [p])
  have hn : state p g ≠ 0 := by
    intro e
    have he := congrFun e (pack x y b)
    rw [state,ite_eq_left ⟨valid_pack hl _,holes_pack hl⟩,B_pack] at he
    exact hb he
  exact ⟨_,normalized_unit ((supported p g).embed u) hn,
    (highest_spin (count hg) (highest hg hr)).smul _⟩

end Singlet

theorem allowed_spin (hL : 4 ≤ L) (u : Option ℝ) (S : ℝ) (hs : 0 ≤ S) :
    (sector L u S).Nonempty ↔ ∃ m : ℕ, 2*m+2 ≤ L^2 ∧ S = sMax L - m := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := sector_exists hL h
    obtain ⟨_,_,m,_,_,_,_,_,_,hz,_,hh⟩ := top_rep hL hf.1.1 (unit_ne hf.1) he
    refine ⟨m,?_,hh _ hs hf.2⟩
    unfold sMax at hz
    exact_mod_cast (show 2*(m:ℝ)+2 ≤ (L:ℝ)^2 by linarith only [hz])
  · rintro ⟨m,hm,rfl⟩
    exact Singlet.witness u hm

end Hubbard
