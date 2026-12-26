module

public import FiniteU.Forms
public import Nagaoka.Bridge

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

section
omit [NeZero L]

theorem shifts_eq (hL : 4 ≤ L) (F : Site L → ℂ) :
    ∑ a ∈ shifts, F a = (F right + F (-right)) + (F up + F (-up)) := by
  have hc : (shifts (L:=L)).card = 4 := (Nagaoka.four_distinct hL).1
  unfold shifts at *
  have h₁ : (right : Site L) ∉ ({-right,up,-up} : Finset (Site L)) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    have := card_insert_le (-right) ({up,-up} : Finset (Site L))
    have := card_insert_le up ({-up} : Finset (Site L))
    simp only [card_singleton] at *
    omega
  rw [card_insert_of_notMem h₁] at hc
  have h₂ : -right ∉ ({up,-up} : Finset (Site L)) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    have := card_insert_le up ({-up} : Finset (Site L))
    simp only [card_singleton] at *
    omega
  rw [card_insert_of_notMem h₂] at hc
  have h₃ : up ∉ ({-up} : Finset (Site L)) := by
    intro h
    rw [insert_eq_of_mem h,card_singleton] at hc
    contradiction
  rw [sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton,add_assoc]

theorem step_ne (hL : 4 ≤ L) {a : Site L} (ha : a ∈ shifts) (x : Site L) : x ≠ x+a := by
  intro h
  have he : a = 0 := add_left_cancel (h.symm.trans (add_zero x).symm)
  subst a
  exact (Nagaoka.four_distinct hL).2 ha

end

theorem sum_reverse {M : Type} [AddCommMonoid M] (F : Site L → Site L → M) :
    ∑ a ∈ shifts, ∑ x, F x (x+a) = ∑ a ∈ shifts, ∑ x, F (x+a) x := by
  have hn (a : Site L) (h : a ∈ shifts) : -a ∈ shifts := by
    simp only [shifts,mem_insert,mem_singleton] at *
    rcases h with rfl|rfl|rfl|rfl <;> simp
  refine sum_bij (fun a _ => -a) hn (fun _ _ _ _ h => neg_injective h)
    (fun a h => ⟨-a,hn a h,neg_neg a⟩) fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => by simp)

def Adj (P Q : Op L) : Prop := ∀ f g, pair (P f) g = pair f (Q g)

variable {P Q R S : Op L}

theorem Adj.symm (h : Adj P Q) : Adj Q P := by
  intro f g
  rw [pair_comm,← h g f,pair_comm]

theorem Adj.mul (hp : Adj P Q) (hr : Adj R S) : Adj (P*R) (S*Q) := by
  intro f g
  rw [mul_apply_eq_comp,hp,hr,mul_apply_eq_comp]

theorem Adj.add (hp : Adj P Q) (hr : Adj R S) : Adj (P+R) (Q+S) := by
  intro f g
  rw [LinearMap.add_apply,LinearMap.add_apply,pair_add,hp,hr,pair_add']

theorem Adj.sum {ι : Type} (s : Finset ι) {P Q : ι → Op L}
    (h : ∀ i, Adj (P i) (Q i)) : Adj (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  intro f g
  rw [LinearMap.sum_apply,LinearMap.sum_apply,pair_sum,pair_comm f,pair_sum]
  exact sum_congr rfl fun i _ => (h i f g).trans (pair_comm _ _)

theorem adj_diag (w : Cfg L → ℝ) : Adj (diag w) (diag w) := by
  intro f g
  refine sum_congr rfl fun c _ => ?_
  simp only [diag_apply,Complex.real_smul,map_mul,conj_ofReal]
  rw [mul_assoc,mul_left_comm]

theorem adj_bit (i : Mode L) (p : Bool) : Adj (bit i p) (bit i (!p)) := by
  intro f g
  refine Fintype.sum_equiv (flipEquiv i) _ _ fun c => ?_
  change (bit i p f c * conj (g c)).re =
    (f (toggle i c) * conj (bit i (!p) g (toggle i c))).re
  cases p <;> by_cases hc : i ∈ c <;> simp [bit_apply,hc,mul_assoc,mul_left_comm]

theorem adj_destroy (i : Mode L) : Adj (destroy i) (create i) := adj_bit i i.2

theorem adj_hop (x y : Site L) (s : Bool) : Adj (hop x y s) (hop y x s) :=
  (adj_destroy _).symm.mul (adj_destroy _)

theorem adj_T : Adj (T L) (T L) := by
  unfold T
  conv_rhs => rw [sum_reverse (fun x y : Site L => hop x y true + hop x y false)]
  exact Adj.sum _ fun a => Adj.sum _ fun x => (adj_hop _ _ _).add (adj_hop _ _ _)

theorem adj_H (u : Option ℝ) : Adj (H L u) (H L u) := by
  unfold H cut
  rw [mul_assoc]
  have h := (adj_diag (L:=L) (fun c => if Valid u c then 1 else 0))
  simpa only [mul_assoc] using h.mul ((adj_T.add (adj_diag (fun c => u.getD 0 * D c))).mul h)

theorem adj_raise : Adj (raise L) (lower L) :=
  Adj.sum _ fun _ => (adj_destroy _).symm.mul (adj_destroy _)

theorem Adj.flip_comm (hp : Adj P Q) (hr : Adj R S) (h : P * R = R * P) : Q * S = S * Q := by
  refine LinearMap.ext fun f => pair_ext fun g => ?_
  rw [(hr.mul hp).symm,← h,(hp.mul hr).symm]

end Hubbard
