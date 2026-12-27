/- A-v66, example following Theorem pg-fermat-relative-count.
The two-part case amounts to choosing two companions for the first coordinate. -/
module
public import NcCubic.PaperFermatPairs
public import NcCubic.PaperFermatRank
public import NcCubic.PaperFermatStackShape

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Six
open Finset
set_option maxHeartbeats 450000

theorem count_cases (ρ : Partition 6) : count ρ = 1 ∨ count ρ = 2 := by
  have := parts_pos ρ (by decide)
  have := parts_le ρ
  unfold count
  omega

theorem one : count (onePart (by decide : 3 ≤ 6)) = 1 := one_count _

theorem single_eq (ρ : Partition 6) (hρ : count ρ = 1) : ρ = onePart (by decide) :=
  Subtype.ext (Finpartition.ext ((single_parts ρ hρ).trans (single_parts _ one).symm))

theorem single_count : restrictedStirling 6 1 = 1 := stirling_one (by decide)

theorem other (ρ : Partition 6) (hρ : count ρ = 2) (B : Part ρ) :
    B.val.card = 3 := by
  obtain ⟨i,hi⟩ := ρ.val.nonempty_of_mem_parts B.property
  have hl := part_large ρ B
  have hu : 3 ≤ (ρ.val.part i)ᶜ.card := (distinguished i ⟨ρ,hρ⟩).property.2.2
  rw [ρ.val.part_eq_of_mem B.property hi,card_compl,Fintype.card_fin] at hu
  omega

theorem double_count : restrictedStirling 6 2 = 10 := by
  rw [stirling_two_choose (by decide : 0 < 6),show 6-4 = 2 by decide,Icc_self,sum_singleton]
  decide

theorem shape_eq (ρ τ : Partition 6) : shape ρ = shape τ ↔ count ρ = count τ := by
  constructor
  · intro h
    obtain ⟨e,-⟩ := (shape_equiv ρ τ).mp h
    exact Fintype.card_congr e
  intro h
  rcases count_cases ρ with hρ | hρ
  · rw [single_eq ρ hρ,single_eq τ (h.symm.trans hρ)]
  refine (shape_equiv ρ τ).mpr ⟨Fintype.equivOfCardEq h,fun B => ?_⟩
  exact (other ρ hρ B).trans (other τ (h.symm.trans hρ) _).symm

abbrev halves := {ρ : Partition 6 // count ρ = 2}

theorem shapes_count : Nat.card (Shapes 6) = 2 := by
  obtain ⟨ρ⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card halves by
    change 0 < restrictedStirling 6 2
    rw [double_count]
    decide)).1
  apply Nat.card_eq_two_iff.mpr
  refine ⟨shape (onePart (by decide)),shape ρ.val,?_,?_⟩
  · rw [ne_eq,shape_eq,one,ρ.property]
    decide
  ext t
  obtain ⟨τ,rfl⟩ := shape_surjective 6 t
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,shape_eq,one,ρ.property,
    Set.mem_univ,iff_true] using count_cases τ

theorem sizes_cases (ρ : Partition 6) :
    (sizes ρ = {6} ∧ count ρ = 1) ∨ (sizes ρ = {3,3} ∧ count ρ = 2) := by
  have hs : (sizes ρ).card = count ρ := by
    rw [sizes, Multiset.card_map,← Finset.card,Finset.card_univ]
  rcases count_cases ρ with h | h
  · left
    obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (hs.trans h)
    have he := sizes_sum ρ
    rw [hi,Multiset.sum_singleton] at he
    exact ⟨by rw [hi,he],h⟩
  right
  have he : ∀ x ∈ sizes ρ, x = 3 := by
    intro x hx
    obtain ⟨B,_,rfl⟩ := Multiset.mem_map.mp hx
    exact other ρ h B
  exact ⟨by
    have hr := Multiset.eq_replicate_of_mem he
    rw [hr,hs,h]
    rfl,h⟩

theorem all_count : Nat.card (irreducibleComponents (PrimeSpectrum (Fixed 6))) = 11 := by
  rw [components_count (by decide : 5 ≤ 6),show Finset.Icc 1 (6/3) = {1,2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),single_count,double_count]

theorem sizes_one (ρ : Partition 6) : count ρ = 1 ↔ sizes ρ = {6} := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rcases sizes_cases ρ with ⟨e,-⟩ | ⟨-,e⟩
    · exact e
    omega
  exact (show (sizes ρ).card = count ρ by
    rw [sizes, Multiset.card_map,← Finset.card,Finset.card_univ]).symm.trans
      (by rw [h,Multiset.card_singleton])

theorem sizes_two (ρ : Partition 6) : count ρ = 2 ↔ sizes ρ = {3,3} := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rcases sizes_cases ρ with ⟨-,e⟩ | ⟨e,-⟩
    · omega
    exact e
  exact (show (sizes ρ).card = count ρ by
    rw [sizes, Multiset.card_map,← Finset.card,Finset.card_univ]).symm.trans
      (by rw [h]; simp)

abbrev Component := ↥(irreducibleComponents (PrimeSpectrum (Fixed 6)))

def kind (Z : Component) : Multiset ℕ := sizes ((componentEquiv (by decide : 5 ≤ 6)).symm Z)

theorem counts :
    Nat.card {Z : Component // kind Z = {6}} = 1 ∧
    Nat.card {Z : Component // kind Z = {3,3}} = 10 := by
  let e := componentEquiv (by decide : 5 ≤ 6)
  have h (ρ : Partition 6) : kind (e ρ) = sizes ρ := congrArg sizes (e.symm_apply_apply ρ)
  constructor
  · let a : {ρ : Partition 6 // count ρ = 1} ≃ {Z : Component // kind Z = {6}} :=
      Equiv.subtypeEquiv e (fun ρ => by rw [h]; exact sizes_one ρ)
    exact (Nat.card_congr a.symm).trans single_count
  · let a : halves ≃ {Z : Component // kind Z = {3,3}} :=
      Equiv.subtypeEquiv e (fun ρ => by rw [h]; exact sizes_two ρ)
    exact (Nat.card_congr a.symm).trans double_count

open MvPolynomial AlgebraicGeometry Geometry JacobiRestriction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

/-- Generic rank on the projective cubic and on the ambient projective space. -/
def generic (x : Fixed 6 →ₐ[ℂ] ℂ) (r : ℕ) :=
  ChartEvaluation.GenericRanks (inclusion 4) (cubic 6) (tensor x) (homogeneous 6)
    (cubicIdeal 4) (contractionProjectiveBracket (cubic 6) (tensor x) (homogeneous 6))
    (algebraicBivectorBracket (structureMap 4) (realize (n := 4) (by decide) (tensor x))) r

/-- Rank on a dense principal open, with dense complex points. -/
def HasRank (Z : Component) (r : ℕ) : Prop :=
  ∃ a : Fixed 6, let U := Z.val ∩ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (Fixed 6)))
    closure (complexPoint '' {x | complexPoint x ∈ U}) = Z.val ∧
    ∀ x, complexPoint x ∈ U → generic x r

theorem ranks (Z : Component) :
    (kind Z = {6} ∧ HasRank Z 2) ∨ (kind Z = {3,3} ∧ HasRank Z 4) := by
  let e := componentEquiv (by decide : 5 ≤ 6)
  obtain ⟨ρ,rfl⟩ := e.surjective Z
  have hr : HasRank (e ρ) (2 * count ρ) :=
    ⟨fixedQuotient 6 (pivotProduct ρ),dense_complex (by decide) ρ,
      rank_at (n := 4) (by decide) ρ⟩
  rw [show kind (e ρ) = sizes ρ from congrArg sizes (e.symm_apply_apply ρ)]
  rcases sizes_cases ρ with ⟨d,h⟩ | ⟨d,h⟩
  · rw [h] at hr
    exact .inl ⟨d,hr⟩
  rw [h] at hr
  exact .inr ⟨d,hr⟩

end NcCubic.Paper.Fermat.Six
