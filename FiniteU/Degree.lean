module

public import FiniteU.Electronic

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

/-- Equal-doublon edges in the projected block are kept exactly.
On the other edges use reciprocal weights in the two directions. -/
def keep (c : Cfg L) : ℝ := if D c = 0 then 0 else 1

def rate (q : ℝ) (c d : Cfg L) : ℝ :=
  if D c < D d then q else if D d < D c then q⁻¹ else keep c

def charge (q : ℝ) (s : Bool) (x y : Site L) (c : Cfg L) : ℝ :=
  if Move s x y c then rate q c (jump s x y c) else 0

def row (q : ℝ) (c : Cfg L) : ℝ :=
  ∑ a ∈ shifts, ∑ x, ∑ s : Bool, charge q s x (x+a) c

def flag (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def localCost (q r k : ℝ) (a b d e : Prop) [Decidable a] [Decidable b]
    [Decidable d] [Decidable e] : ℝ :=
  if a ∧ ¬d then if b then (if e then k else q) else (if e then r else k) else 0

/-- The two possible spins are counted with the same hole direction.
The first four inputs are the A,B bits at the first and second site. -/
theorem local_degree {q r k : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (a b d e : Prop) [Decidable a] [Decidable b] [Decidable d] [Decidable e] :
    localCost q r k a b d e + localCost q r k e d b a ≤
      k * (flag (a ∧ ¬b) + flag (e ∧ ¬d)) + q * (flag b + flag e) + 2 * r * flag (e ∧ ¬d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> by_cases he : e <;>
    simp [localCost,flag,ha,hb,hd,he] <;> linarith only [hq,hr,hk]

theorem charge_bits (q : ℝ) (s : Bool) (x y : Site L) (c : Cfg L) :
    charge q s x y c = localCost q q⁻¹ (keep c)
      ((x,s) ∈ c) ((x,!s) ∈ c) ((y,s) ∈ c) ((y,!s) ∈ c) := by
  unfold charge localCost
  by_cases h : Move s x y c
  · rw [ite_eq_left h,ite_eq_left (show (x,s) ∈ c ∧ (y,s) ∉ c from h)]
    have hd := h.delta
    unfold rate
    split_ifs at hd ⊢ <;> first | rfl | omega
  · rw [ite_eq_right h,ite_eq_right (show ¬ ((x,s) ∈ c ∧ (y,s) ∉ c) from h)]

theorem charge_bound {q : ℝ} (hq : 0 < q) (x y : Site L) (c : Cfg L) :
    charge q true x y c + charge q false y x c ≤
      keep c * (flag (x ∈ holes c) + flag (y ∈ B c \ A c)) +
      q * (flag (x ∈ B c) + flag (y ∈ B c)) + 2 * q⁻¹ * flag (y ∈ B c \ A c) := by
  have hk : 0 ≤ keep c := by unfold keep; split <;> norm_num
  simp only [charge_bits,Bool.not_true,Bool.not_false,holes,mem_sdiff,mem_A,mem_B]
  exact local_degree hq.le (inv_nonneg.mpr hq.le) hk _ _ _ _

theorem sum_flag (s : Finset (Site L)) : ∑ x, flag (x ∈ s) = (s.card:ℝ) := by
  simp only [flag,sum_boole,filter_mem_eq_inter,univ_inter]

theorem sum_flag_shift (s : Finset (Site L)) (a : Site L) :
    ∑ x, flag (x+a ∈ s) = (s.card:ℝ) :=
  (Equiv.sum_comp (Equiv.addRight a) (fun x => flag (x ∈ s))).trans (sum_flag s)

theorem row_le (hL : 4 ≤ L) {q : ℝ} (hq : 0 < q) {u : Option ℝ} {c : Cfg L}
    (hc : Valid u c) :
    row q c ≤ keep c * (8 + 8 * D c) + 8 * q * (B c).card + 8 * q⁻¹ * D c := by
  have he : row q c = ∑ a ∈ shifts, ∑ x, (charge q true x (x+a) c + charge q false (x+a) x c) := by
    simp only [row,Fintype.sum_bool,sum_add_distrib]
    rw [sum_reverse (fun x y : Site L => charge q false x y c)]
  rw [he]
  apply (sum_le_sum (s:=shifts) (fun a _ =>
    sum_le_sum (s:=univ) fun x _ => charge_bound hq x (x+a) c)).trans_eq
  simp only [sum_add_distrib,← mul_sum,sum_flag,sum_flag_shift,holes_count hc,
    sum_const,nsmul_eq_mul,show (shifts (L:=L)).card = 4 from (Nagaoka.four_distinct hL).1]
  unfold D
  push_cast
  ring

end Hubbard
