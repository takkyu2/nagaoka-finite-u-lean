module

public import FiniteU.Labels

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

namespace Trial

/-- The down electrons sit on the odd sites of the dimers. Exactly
one up vacancy belongs to each strip and to each dimer. -/
def Support (c : Cfg L) : Prop :=
  B c = fixed L ∧ (A c).card = (fixed L).card + 2 ∧ (A c).image tag = labels L

instance (c : Cfg L) : Decidable (Support c) := by unfold Support; infer_instance

variable {c : Cfg L} {x y : Site L}

theorem ref_support (hL : 8 ≤ L) : Support (config (reference L) (fixed L)) := by
  simp [Support,ref_card hL,labels]

theorem Support.valid (h : Support c) (v : ℝ) : Valid (some v) c :=
  ⟨h.2.1.trans (by rw [h.1]),by simp⟩

theorem Support.inj (h : Support c) (hL : 8 ≤ L) : Set.InjOn tag (A c : Set (Site L)) :=
  card_image_iff.mp (by rw [h.2.2,labels_card hL,h.2.1])

theorem Support.uniq (h : Support c) (hL : 8 ≤ L) (hx : x ∈ A c)
    (hy : y ∈ A c) (he : tag x = tag y) : x = y := h.inj hL hx hy he

theorem Move_A (h : Move true x y c) : A (jump true x y c) = insert y ((A c).erase x) :=
  h.sites_eq

theorem Move_B (h : Move false x y c) : B (jump false x y c) = insert y ((B c).erase x) :=
  h.sites_eq

theorem Support.down (h : Support c) (hm : Move false x y c) :
    ¬ Support (jump false x y c) := by
  intro hv
  have hy : y ∈ B (jump false x y c) := by rw [Move_B hm]; exact mem_insert_self _ _
  rw [hv.1,← h.1] at hy
  exact hm.2 (mem_B.mp hy)

theorem Support.up_iff (h : Support c) (hL : 8 ≤ L) (hm : Move true x y c) :
    Support (jump true x y c) ↔ tag y = tag x := by
  have hx := mem_A.mpr hm.1
  have he : (A c).image tag = insert (tag x) (((A c).erase x).image tag) := by
    rw [← image_insert,insert_erase hx]
  constructor
  · intro hv
    have ht : tag x ∈ (A (jump true x y c)).image tag := by
      rw [hv.2.2,← h.2.2]
      exact mem_image_of_mem _ hx
    rw [Move_A hm,image_insert,mem_insert] at ht
    rcases ht with ht|ht
    · exact ht.symm
    obtain ⟨z,hz,hz'⟩ := mem_image.mp ht
    exact ((mem_erase.mp hz).1 (h.uniq hL (mem_erase.mp hz).2 hx hz')).elim
  · intro ht
    refine ⟨(show B (jump true x y c) = B c from hm.other_eq).trans h.1,
      hm.Acard.trans h.2.1,?_⟩
    rw [Move_A hm,image_insert,ht,← he,h.2.2]

theorem Support.between_free (h : Support c) (hL : 8 ≤ L) (ha : x ∈ A c ∨ y ∈ A c)
    (he : tag x = tag y) (z : Site L) (hz : rank x < rank z) (hz' : rank z < rank y) :
    z ∈ A c ↔ z ∈ B c := by
  have ht := between he hz hz'
  have h₀ : z ∉ A c := by
    intro h'
    rcases ha with hx|hy
    · exact hz.ne (congrArg rank (h.uniq hL hx h' ht.symm))
    · exact hz'.ne (congrArg rank (h.uniq hL h' hy (ht.trans he)))
  have hb : z ∉ B c := by
    rw [h.1]
    intro h'
    have hy := (mem_fixed.mp h').1
    have hy' := mt (same_strip ht).mpr hy
    have h₁ := (dimer_tight hy' ht.symm hz).2
    have h₂ := (dimer_tight hy (ht.trans he) hz').1
    omega
  exact iff_of_false h₀ hb

def polarity (x : Site L) : ℝ := if strip x then -1 else 1

theorem Support.coeff (h : Support c) (hL : 8 ≤ L) (hm : Move true x y c)
    (he : tag y = tag x) : Hubbard.coeff true x y c = (polarity x : ℂ) := by
  have ha := mem_A.mpr hm.1
  have hb := mt mem_A.mp hm.2
  rw [coeff_form,sign_second,sign_second,ite_eq_left (rfl : true = true)]
  have hx : x ∈ B c ↔ ¬ strip x ∧ x.2.val % 2 = 1 := by rw [h.1,mem_fixed]
  have hy : y ∈ B c ↔ ¬ strip x ∧ y.2.val % 2 = 1 := by rw [h.1,mem_fixed,same_strip he]
  rcases lt_or_gt_of_ne (rank_inj.ne hm.ne) with ht|ht
  · have hl := lead_cross ht (h.between_free hL (.inl ha) he.symm)
    by_cases hs : strip x
    · simp only [orient,ht,ite_true,polarity,hs,hx,hy,not_true_eq_false,false_and,
        ite_false,parity,ha] at hl ⊢
      push_cast
      linear_combination hl
    have hd := dimer_tight hs he.symm ht
    simp only [orient,ht,ite_true,polarity,hs,hx,hy,hd.1,hd.2,not_false_eq_true,
      true_and,ite_false,parity,ha] at hl ⊢
    norm_num at hl ⊢
    linear_combination -hl
  · have hl := lead_cross ht (h.between_free hL (.inr ha) he)
    by_cases hs : strip x
    · simp only [orient,not_lt_of_ge ht.le,polarity,hs,hx,hy,not_true_eq_false,false_and,
        ite_false,ite_true,parity,hb] at hl ⊢
      push_cast
      linear_combination -hl
    have hd := dimer_tight (mt (same_strip he).mp hs) he ht
    simp only [orient,not_lt_of_ge ht.le,polarity,hs,hx,hy,hd.1,hd.2,not_false_eq_true,
      true_and,ite_false,ite_true,parity,hb] at hl ⊢
    norm_num at hl ⊢
    linear_combination hl

end Trial
end Hubbard
