module

public import FiniteU.Variational
public import Nagaoka.ElectronGround

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Hubbard

variable {L : ℕ} [NeZero L]

def config (a b : Finset (Site L)) : Cfg L :=
  univ.filter fun i => if i.2 then i.1 ∈ a else i.1 ∈ b

@[simp] theorem A_config (a b : Finset (Site L)) : A (config a b) = a := by
  ext x; simp [config]

@[simp] theorem B_config (a b : Finset (Site L)) : B (config a b) = b := by
  ext x; simp [config]

theorem cfg_ext {c d : Cfg L} (ha : A c = A d) (hb : B c = B d) : c = d := by
  ext ⟨x,s⟩
  cases s
  · rw [← mem_B,← mem_B,hb]
  · rw [← mem_A,← mem_A,ha]

@[simp] theorem config_AB (c : Cfg L) : config (A c) (B c) = c := cfg_ext (A_config _ _) (B_config _ _)

def pack (x y : Site L) (b : Finset (Site L)) : Cfg L := config (insert x (insert y b)) b
def holes (c : Cfg L) := A c \ B c

variable {c : Cfg L} {x y z t : Site L} {b d : Finset (Site L)} {u : Option ℝ}

@[simp] theorem A_pack (x y : Site L) (b : Finset (Site L)) :
    A (pack x y b) = insert x (insert y b) := A_config _ _

@[simp] theorem B_pack (x y : Site L) (b : Finset (Site L)) : B (pack x y b) = b := B_config _ _

theorem pack_swap (x y : Site L) (b : Finset (Site L)) : pack y x b = pack x y b := by
  unfold pack
  rw [insert_comm]

theorem D_zero : D c = 0 ↔ B c ⊆ A c := by simp [D,sdiff_eq_empty_iff_subset]

@[simp] theorem D_pack (x y : Site L) (b : Finset (Site L)) : D (pack x y b) = 0 := by
  rw [D_zero,B_pack,A_pack]
  exact fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)

theorem valid_pack (h : Nagaoka.Legal x y b) (u : Option ℝ) : Valid u (pack x y b) := by
  refine ⟨?_, fun _ => D_pack _ _ _⟩
  rw [A_pack,B_pack,card_insert_of_notMem (by simp [h.1,h.2.1]),card_insert_of_notMem h.2.2]

theorem holes_pack (h : Nagaoka.Legal x y b) : holes (pack x y b) = {x,y} := by
  ext i
  simp only [holes,A_pack,B_pack,mem_sdiff,mem_insert,mem_singleton]
  by_cases hi : i ∈ b
  · have hx : i ≠ x := fun e => h.2.1 (e ▸ hi)
    have hy : i ≠ y := fun e => h.2.2 (e ▸ hi)
    simp [hi,hx,hy]
  · simp [hi]

theorem holes_count (h : Valid u c) : (holes c).card = 2 + D c := by
  have h₁ := card_sdiff_add_card_inter (A c) (B c)
  have h₂ := card_sdiff_add_card_inter (B c) (A c)
  rw [inter_comm] at h₂
  unfold holes D
  have := h.1
  omega

theorem unpack (h : Valid none c) :
    ∃ x y b, Nagaoka.Legal x y b ∧ pack x y b = c := by
  have hh := holes_count h
  rw [h.2 rfl,add_zero] at hh
  obtain ⟨x,y,hxy,hp⟩ := card_eq_two.mp hh
  have hx : x ∈ holes c := by simp [hp]
  have hy : y ∈ holes c := by simp [hp]
  refine ⟨x,y,B c,⟨hxy,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2⟩,cfg_ext ?_ (B_pack _ _ _)⟩
  have hu : holes c ∪ B c = A c := sdiff_union_of_subset (D_zero.mp (h.2 rfl))
  rw [hp] at hu
  simpa using hu

theorem pack_iff (h : Nagaoka.Legal x y b) (k : Nagaoka.Legal z t d) :
    pack z t d = pack x y b ↔ d = b ∧ ((z = x ∧ t = y) ∨ (z = y ∧ t = x)) := by
  constructor
  · intro he
    have hb := congrArg B he
    rw [B_pack,B_pack] at hb
    have hh := congrArg holes he
    rw [holes_pack h,holes_pack k] at hh
    have hz : z ∈ ({x,y} : Finset _) := hh ▸ mem_insert_self _ _
    have ht : t ∈ ({x,y} : Finset _) := hh ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hz ht
    exact ⟨hb, by rcases hz with rfl|rfl <;> rcases ht with rfl|rfl <;> first | exact (k.1 rfl).elim | simp⟩
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact pack_swap _ _ _

def orient (x y : Site L) : ℂ := if rank y < rank x then -1 else 1

omit [NeZero L] in
@[simp] theorem orient_sq (x y : Site L) : orient x y * orient x y = 1 := by
  unfold orient
  split <;> simp

omit [NeZero L] in
@[simp] theorem orient_norm (x y : Site L) : normSq (orient x y) = 1 := by
  unfold orient
  split <;> simp

omit [NeZero L] in
@[simp] theorem orient_conj (x y : Site L) : conj (orient x y) = orient x y := by
  unfold orient
  split <;> simp

theorem orient_flip (h : x ≠ y) : orient y x = -orient x y := by
  rcases lt_or_gt_of_ne (rank_inj.ne h) with h'|h' <;> simp [orient,h',not_lt_of_ge h'.le]

def pull (f : Ket L) : Nagaoka.Wave (Site L) := fun x y b =>
  if Nagaoka.Legal x y b then orient x y * f (pack x y b) else 0

theorem pull_phys (f : Ket L) : Nagaoka.Physical (pull f) := by
  refine ⟨fun x y b => ?_,fun x y b h => by simp [pull,h]⟩
  by_cases h : Nagaoka.Legal x y b
  · simp only [pull,h,h.symm,ite_true,orient_flip h.1,neg_mul,pack_swap x y]
  · simp [pull,h,show ¬ Nagaoka.Legal y x b from fun he => h he.symm]

theorem pull_weight {m : ℕ} {f : Ket L} (hw : Weight m f) : Nagaoka.Weight m (pull f) := by
  intro x y b h
  simp [pull,hw (pack x y b) (by simpa only [B_pack] using h)]

end Hubbard
