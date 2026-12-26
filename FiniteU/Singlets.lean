module

public import FiniteU.Gauge

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

/-! A nonzero highest vector in every admissible sector, by inserting
disjoint singlets on occupied sites. This also rules out an empty-set
interpretation of the sector bound for any physical spin. -/

namespace Singlet

abbrev Texture (L : ℕ) := Finset (Site L) → ℂ

def addDown (x : Site L) (g : Texture L) : Texture L :=
  fun b => if x ∈ b then g (b.erase x) else 0

def R (g : Texture L) : Texture L :=
  fun b => ∑ i, if i ∈ b then 0 else g (insert i b)

theorem cancel {x : Site L} {g : Texture L} (h : ∀ b, x ∈ b → g b = 0) (hr : R g = 0) :
    R (addDown x g) = g := by
  funext b
  rw [R]
  by_cases hx : x ∈ b
  · have he := congrFun hr (b.erase x)
    rw [R,Pi.zero_apply] at he
    rw [h b hx]
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) he
    by_cases hi : i = x
    · subst i
      simp [hx,h b hx]
    · simp [addDown,hi,hx,erase_insert_of_ne hi]
  · rw [sum_eq_single x]
    · simp [hx,addDown]
    · intro i _ hi
      simp [addDown,hx,Ne.symm hi]
    · simp

def In (t : Finset (Site L)) (m : ℕ) (g : Texture L) :=
  ∀ b, g b ≠ 0 → b ⊆ t ∧ b.card = m

omit [NeZero L] in
theorem add_in {t s : Finset (Site L)} {m : ℕ} {g : Texture L} {x : Site L}
    (h : In t m g) (hs : t ⊆ s) (hx : x ∈ s) : In s (m+1) (addDown x g) := by
  intro b hb
  by_cases he : x ∈ b
  · rw [addDown,ite_eq_left he] at hb
    obtain ⟨ht,hc⟩ := h _ hb
    exact ⟨by simpa only [insert_erase he] using
      (insert_subset_iff.mpr ⟨hx,ht.trans hs⟩),by rw [← card_erase_add_one he,hc]⟩
  · exact (hb (ite_eq_right he)).elim

theorem build (t : Finset (Site L)) (m : ℕ) (hm : 2*m ≤ t.card) :
    ∃ g : Texture L, In t m g ∧ (∃ b, g b ≠ 0) ∧ R g = 0 := by
  induction m generalizing t with
  | zero =>
    refine ⟨fun b => if b = ∅ then 1 else 0,?_,⟨∅,by simp⟩,?_⟩
    · intro b hb
      by_cases h : b = ∅ <;> simp_all
    · funext b; simp [R]
  | succ m ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < t.card by omega)
    let s := (t.erase x).erase y
    have he : y ∈ t.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
    have hs : 2*m ≤ s.card := by
      unfold s
      rw [card_erase_of_mem he,card_erase_of_mem hx]
      omega
    obtain ⟨g,hg,⟨b,hb⟩,hr⟩ := ih s hs
    have ht : s ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
    have h₁ : x ∉ s := by simp [s]
    have h₂ : y ∉ s := by simp [s]
    have h₀ (z : Site L) (hz : z ∉ s) (d : Finset (Site L)) (hd : z ∈ d) : g d = 0 := by
      by_contra hn
      exact hz ((hg d hn).1 hd)
    refine ⟨addDown x g - addDown y g,?_,⟨insert x b,?_⟩,?_⟩
    · intro d hd
      by_cases h : addDown x g d = 0
      · apply add_in hg ht hy
        exact fun e => hd (by simp [h,e])
      · exact add_in hg ht hx _ h
    · have ha := mt (fun h => (hg b hb).1 h) h₁
      have hc := mt (fun h => (hg b hb).1 h) h₂
      simp [addDown,ha,hc,hxy.symm,hb]
    · have hsub (f g : Texture L) : R (f-g) = R f - R g := by
        funext d
        rw [R,Pi.sub_apply,R,R,← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        split <;> simp
      rw [hsub,cancel (h₀ x h₁) hr,cancel (h₀ y h₂) hr,sub_self]

end Singlet
end Hubbard
