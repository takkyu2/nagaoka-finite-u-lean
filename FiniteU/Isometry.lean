module

public import FiniteU.Projected

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

theorem count_pack (F : Cfg L → ℝ) (h : ∀ c, ¬ Valid none c → F c = 0) (c : Cfg L) :
    (∑ b, ∑ y, ∑ x, if Nagaoka.Legal x y b ∧ pack x y b = c then F c else 0) = 2 * F c := by
  by_cases hc : Valid none c
  · obtain ⟨x,y,b,hb,rfl⟩ := unpack hc
    let v := F (pack x y b)
    have hp (d : Finset (Site L)) (t z : Site L) :
        (if Nagaoka.Legal z t d ∧ pack z t d = pack x y b then v else 0) =
        if d = b then (if t = y then (if z = x then v else 0) else 0) +
          (if t = x then (if z = y then v else 0) else 0) else 0 := by
      have he : Nagaoka.Legal z t d ∧ pack z t d = pack x y b ↔
          d = b ∧ ((z = x ∧ t = y) ∨ (z = y ∧ t = x)) := by
        refine ⟨fun h => (pack_iff hb h.1).mp h.2,?_⟩
        rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
        · exact ⟨hb,rfl⟩
        · exact ⟨hb.symm,pack_swap _ _ _⟩
      simp only [he]
      by_cases hd : d = b
      · by_cases ht : t = y
        · subst t; simp [hd,hb.1.symm]
        · simp [hd,ht,ite_and,and_comm]
      · simp [hd]
    unfold v at hp
    simp_rw [hp]
    simp [sum_add_distrib,two_mul]
  · simp [h c hc]

theorem sum_pack (F : Cfg L → ℝ) (h : ∀ c, ¬ Valid none c → F c = 0) :
    (∑ b, ∑ y, ∑ x, if Nagaoka.Legal x y b then F (pack x y b) else 0) = 2 * ∑ c, F c := by
  rw [mul_sum]
  simp_rw [← count_pack F h]
  rw [sum_comm (f:=fun (c : Cfg L) b =>
    ∑ y, ∑ x, if Nagaoka.Legal x y b ∧ pack x y b = c then F c else 0)]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hl : Nagaoka.Legal x y b <;> simp [hl]

theorem pull_pair {f g : Ket L} (hg : Physical none g) :
    Nagaoka.pair (pull f) (pull g) = 2 * pair f g := by
  rw [pair,← sum_pack _ (fun c h => by simp [hg c h])]
  refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : Nagaoka.Legal x y b
  · simp only [pull,h,ite_true,map_mul,orient_conj]
    rw [mul_mul_mul_comm,orient_sq,one_mul]
  · simp [pull,h]

theorem pull_mass {f : Ket L} (hp : Physical none f) : Nagaoka.mass (pull f) = 2 * mass f := by
  rw [← Nagaoka.pair_self,pull_pair hp,pair_self]

theorem lift_wave {g : Nagaoka.Wave (Site L)} (hg : Nagaoka.Physical g) :
    ∃ f : Ket L, Physical none f ∧ pull f = g := by
  have hk (c : Cfg L) : ∃ v : ℂ, (¬ Valid none c → v = 0) ∧
      ∀ x y b, Nagaoka.Legal x y b → pack x y b = c → orient x y * v = g x y b := by
    by_cases hc : Valid none c
    · obtain ⟨x,y,b,hb,rfl⟩ := unpack hc
      refine ⟨orient x y * g x y b, fun h => False.elim (h hc), ?_⟩
      intro z t d hd he
      rcases (pack_iff hb hd).mp he with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · rw [← mul_assoc,orient_sq,one_mul]
      · rw [orient_flip hb.1,hg.1 _ _ _,neg_mul,← mul_assoc,orient_sq,one_mul,neg_neg]
    · exact ⟨0,fun _ => rfl,fun _ _ _ h e => False.elim (hc (e ▸ valid_pack h _))⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hk
  refine ⟨f,fun c => (hf c).1,?_⟩
  funext x y b
  by_cases h : Nagaoka.Legal x y b
  · rw [pull,ite_eq_left h]
    exact (hf _).2 x y b h rfl
  · simp [pull,h,hg.2 x y b h]

theorem of_pull_weight {m : ℕ} {f : Ket L} (hf : Physical none f)
    (hw : Nagaoka.Weight m (pull f)) : Weight m f := by
  intro c hc
  by_cases hp : Valid none c
  · obtain ⟨x,y,b,hb,rfl⟩ := unpack hp
    rw [B_pack] at hc
    have he := hw x y b hc
    rw [pull,ite_eq_left hb] at he
    simpa only [← mul_assoc,orient_sq,one_mul,mul_zero] using congrArg (orient x y * ·) he
  · exact hf _ hp

end Hubbard
