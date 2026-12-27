/- The first two restricted Stirling numbers for the Fermat
components. Choose a distinguished coordinate in the two-part case,
so the complementary parts need not be ordered. -/
module
public import NcCubic.PaperFermatCounting
public import Mathlib.Data.Finset.Powerset

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open Finset
set_option maxHeartbeats 400000

variable {N : ℕ}

theorem count_parts (ρ : Partition N) : count ρ = ρ.val.parts.card :=
  Fintype.card_coe _

theorem single_parts (ρ : Partition N) (h : count ρ = 1) : ρ.val.parts = {univ} := by
  rw [count_parts,card_eq_one] at h
  obtain ⟨B,hB⟩ := h
  have hb := ρ.val.sup_parts
  rw [hB,sup_singleton,id_eq] at hb
  rw [hB,hb]

theorem one_count (h : 3 ≤ N) : count (onePart h) = 1 := by
  unfold onePart count
  exact (Fintype.card_congr (assignmentEquiv _ _)).symm.trans (Fintype.card_unit)

theorem stirling_one (h : 3 ≤ N) : restrictedStirling N 1 = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨onePart h,one_count h⟩,fun ⟨ρ,hρ⟩ => ?_⟩
  exact Subtype.ext (Subtype.ext (Finpartition.ext
    ((single_parts ρ hρ).trans (single_parts _ (one_count h)).symm)))

abbrev pointed (i : Fin N) := {B : Finset (Fin N) // i ∈ B ∧ 3 ≤ B.card ∧ 3 ≤ Bᶜ.card}

theorem double_parts (ρ : Partition N) (h : count ρ = 2) (i : Fin N) :
    ρ.val.parts = {ρ.val.part i, (ρ.val.part i)ᶜ} := by
  rw [count_parts,card_eq_two] at h
  obtain ⟨A,B,hab,hp⟩ := h
  have hd := ρ.val.supIndep
  rw [hp,supIndep_pair hab] at hd
  have hu := ρ.val.sup_parts
  rw [hp,sup_insert,sup_singleton,id_eq,id_eq] at hu
  have eq : B = Aᶜ := by
    ext x
    rw [mem_compl]
    have hx : x ∈ A ∪ B := by rw [show A ∪ B = univ from hu]; exact mem_univ _
    exact ⟨fun hb ha => Finset.disjoint_left.mp hd ha hb,fun ha => (mem_union.mp hx).resolve_left ha⟩
  have hm := ρ.val.part_mem.mpr (mem_univ i)
  rw [hp,mem_insert,mem_singleton] at hm
  rcases hm with ha | hb
  · rw [hp,ha,eq]
  · rw [hp,hb,eq,compl_compl,pair_comm]

def distinguished (i : Fin N) (ρ : {ρ : Partition N // count ρ = 2}) : pointed i :=
  ⟨ρ.val.val.part i,ρ.val.val.mem_part_self.mpr (mem_univ i),
   ρ.val.property _ (ρ.val.val.part_mem.mpr (mem_univ i)),ρ.val.property _ (by
     rw [double_parts ρ.val ρ.property i]
     exact mem_insert_of_mem (mem_singleton_self _))⟩

variable (i : Fin N)

theorem pointed_ne (b : pointed i) : b.val ≠ b.valᶜ := by
  intro h
  exact (mem_compl.mp (h ▸ b.property.1)) b.property.1

def splitOff (b : pointed i) : Partition N := by
  have h : ∀ A ∈ ({b.val,b.valᶜ} : Finset _), 3 ≤ A.card := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl | rfl)
    · exact b.property.2.1
    · exact b.property.2.2
  refine ⟨⟨{b.val,b.valᶜ},(supIndep_pair (pointed_ne i b)).mpr ?_,?_,?_⟩,h⟩
  · exact disjoint_compl_right
  · rw [sup_insert,sup_singleton,id_eq,id_eq]
    exact union_compl _
  · intro hm
    simpa using h ⊥ hm

theorem splitOff_count (b : pointed i) : count (splitOff i b) = 2 := by
  rw [count_parts]
  exact card_pair (pointed_ne i b)

def bipartitions : {ρ : Partition N // count ρ = 2} ≃ pointed i where
  toFun := distinguished i
  invFun b := ⟨splitOff i b,splitOff_count i b⟩
  left_inv ρ := Subtype.ext (Subtype.ext
    (Finpartition.ext (double_parts ρ.val ρ.property i).symm))
  right_inv b := Subtype.ext ((splitOff i b).val.part_eq_of_mem
    (show b.val ∈ ({b.val,b.valᶜ} : Finset _) from mem_insert_self _ _) b.property.1)

theorem stirling_two : restrictedStirling N 2 = Nat.card (pointed i) :=
  Nat.card_congr (bipartitions i)

/-- The block containing the distinguished coordinate contains
exactly r further entries. Its complement must still have size ≥ 3. -/
theorem pointed_fibre (r : ℕ) (hr : r ∈ Icc 2 (N-4)) :
    (univ.filter (fun b : pointed i => (b.val.erase i).card = r)).card =
      (N-1).choose r := by
  have ih : i ∈ (univ : Finset (Fin N)) := mem_univ i
  have he : ((univ : Finset (Fin N)).erase i).card = N - 1 := by
    rw [card_erase_of_mem ih,card_univ,Fintype.card_fin]
  rw [← he,← card_powersetCard]
  refine card_bij (fun b _ => b.val.erase i) ?_ ?_ ?_
  · intro b hb
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),(mem_filter.mp hb).2⟩
  · intro b _ c _ e
    apply Subtype.ext
    rw [← insert_erase b.property.1,e,insert_erase c.property.1]
  · intro A hA
    obtain ⟨hs,ha⟩ := mem_powersetCard.mp hA
    have hi : i ∉ A := fun h => notMem_erase i _ (hs h)
    have heq := erase_insert hi
    have hcount : (insert i A).card = r+1 := (card_insert_of_notMem hi).trans (by rw [ha])
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    have hc : 3 ≤ (insert i A)ᶜ.card := by
      rw [card_compl,Fintype.card_fin,hcount]
      omega
    let b : pointed i := ⟨insert i A,mem_insert_self _ _,by omega,hc⟩
    have hb : b.val.erase i = A := heq
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,by rw [hb,ha]⟩,hb⟩

theorem stirling_two_choose (h : 0 < N) :
    restrictedStirling N 2 = ∑ r ∈ Icc 2 (N-4), (N-1).choose r := by
  let j : Fin N := ⟨0,h⟩
  rw [stirling_two j,Nat.card_eq_fintype_card,← card_univ]
  refine (card_eq_sum_card_fiberwise (f := fun b : pointed j => (b.val.erase j).card)
    (t := Icc 2 (N-4)) ?_).trans ?_
  · intro b _
    have hu := b.property.2.2
    have hl := b.property.2.1
    rw [card_compl,Fintype.card_fin] at hu
    change (b.val.erase j).card ∈ Icc 2 (N-4)
    rw [mem_Icc,card_erase_of_mem b.property.1]
    omega
  · exact sum_congr rfl (fun r => pointed_fibre j r)

end NcCubic.Paper.Fermat
