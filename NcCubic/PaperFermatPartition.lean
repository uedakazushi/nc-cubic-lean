/- Unordered coordinate partitions with all parts of size at least
three. The construction from a block assignment keeps track of the
original block labels through a specified equivalence. -/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Finset

/-- The indexing set in the restricted Stirling number. -/
abbrev Partition (N : ℕ) :=
  {P : Finpartition (univ : Finset (Fin N)) // ∀ B ∈ P.parts, 3 ≤ B.card}

variable {N : ℕ} (ρ : Partition N)
abbrev Part := ↥ρ.val.parts

def owner (i : Fin N) : Part ρ := ⟨ρ.val.part i,ρ.val.part_mem.mpr (mem_univ i)⟩

@[simp] theorem owner_mem (i : Fin N) : i ∈ (owner ρ i).val :=
  ρ.val.mem_part_self.mpr (mem_univ i)

theorem owner_eq_iff {i : Fin N} {B : Part ρ} : owner ρ i = B ↔ i ∈ B.val := by
  constructor
  · rintro rfl
    exact owner_mem ρ i
  · intro h
    exact Subtype.ext (ρ.val.part_eq_of_mem B.property h)

theorem part_large (B : Part ρ) : 3 ≤ B.val.card := ρ.property _ B.property

theorem part_card (B : Part ρ) : 3 ≤ Fintype.card B.val := by
  rw [Fintype.card_coe]
  exact part_large ρ B

theorem owner_surjective : Function.Surjective (owner ρ) := by
  intro B
  obtain ⟨i,hi⟩ := ρ.val.nonempty_of_mem_parts B.property
  exact ⟨i,(owner_eq_iff ρ).mpr hi⟩

theorem sum_parts : ∑ B : Part ρ, B.val.card = N := by
  change ∑ B ∈ ρ.val.parts.attach, B.val.card = N
  rw [Finset.sum_attach ρ.val.parts Finset.card, Finpartition.sum_card_parts,
    card_univ, Fintype.card_fin]

theorem parts_pos (hN : 0 < N) : 1 ≤ Fintype.card (Part ρ) := by
  have : Nonempty (Part ρ) := ⟨owner ρ ⟨0,hN⟩⟩
  exact Fintype.card_pos

theorem parts_le : 3 * Fintype.card (Part ρ) ≤ N := by
  have h := Finset.sum_le_sum (s := univ) (fun B _ => part_large ρ B)
  rw [sum_parts ρ] at h
  simpa [Nat.mul_comm] using h

/-- Choose an injection of three positions into each part. -/
def pivot (B : Part ρ) : Fin 3 ↪ Fin N :=
  ((Fin.castLEEmb (part_card ρ B)).trans (Fintype.equivFin B.val).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

@[simp] theorem pivot_owner (B : Part ρ) (i : Fin 3) : owner ρ (pivot ρ B i) = B :=
  (owner_eq_iff ρ).mpr (((Fintype.equivFin B.val).symm
    (Fin.castLE (part_card ρ B) i)).property)

theorem third {B : Part ρ} {i j : Fin N} :
    ∃ l, owner ρ l = B ∧ l ≠ i ∧ l ≠ j := by
  by_contra! h
  have hh : B.val ⊆ ({i,j} : Finset (Fin N)) := by
    intro l hl
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (h l ((owner_eq_iff ρ).mpr hl))
  have hc := (card_le_card hh).trans (card_insert_le i {j})
  rw [card_singleton] at hc
  have hb := part_large ρ B
  omega

section Assignment
variable {I : Type*} [DecidableEq I] (f : Fin N → I)

def fibre (a : I) : Finset (Fin N) := univ.filter (fun i => f i = a)

@[simp] theorem mem_fibre (a : I) (i : Fin N) : i ∈ fibre f a ↔ f i = a := by simp [fibre]

theorem fibre_eq_part (i : Fin N) :
    fibre f (f i) = (Finpartition.ofSetoid (Setoid.ker f)).part i := by
  ext j
  rw [mem_fibre, Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

variable (h : ∀ a, 3 ≤ (fibre f a).card)

def ofAssignment : Partition N := by
  refine ⟨Finpartition.ofSetoid (Setoid.ker f),?_⟩
  intro B hB
  obtain ⟨i,hi⟩ := (Finpartition.ofSetoid (Setoid.ker f)).nonempty_of_mem_parts hB
  rw [← (Finpartition.ofSetoid (Setoid.ker f)).part_eq_of_mem hB hi, ← fibre_eq_part]
  exact h _

theorem fibre_mem (a : I) : fibre f a ∈ (ofAssignment f h).val.parts := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (fibre f a).card by have := h a; omega)
  rw [← (mem_fibre _ _ _).mp hi, fibre_eq_part]
  exact Finpartition.part_mem _ |>.mpr (mem_univ i)

def assignmentEquiv : I ≃ Part (ofAssignment f h) :=
  Equiv.ofBijective (fun a => ⟨fibre f a,fibre_mem f h a⟩) (by
    constructor
    · intro a b he
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (fibre f a).card by have := h a; omega)
      have he' : fibre f a = fibre f b := congrArg Subtype.val he
      exact ((mem_fibre _ _ _).mp hi).symm.trans ((mem_fibre _ _ _).mp (he' ▸ hi))
    · intro B
      obtain ⟨i,rfl⟩ := owner_surjective (ofAssignment f h) B
      exact ⟨f i,Subtype.ext (fibre_eq_part f i)⟩)

theorem owner_assignment (i : Fin N) :
    owner (ofAssignment f h) i = assignmentEquiv f h (f i) :=
  Subtype.ext (fibre_eq_part f i).symm

end Assignment

def onePart (hN : 3 ≤ N) : Partition N :=
  ofAssignment (fun _ => ()) (by intro a; cases a; simpa [fibre] using hN)

end NcCubic.Paper.Fermat
