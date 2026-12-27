/- A-v66, example following the comparison table. In nine variables
the rank-four components fall into two orbits of different sizes.
The orbits are measured by the actual map to the fixed stack. -/
module
public import NcCubic.PaperFermatUnequal
public import NcCubic.PaperFermatRankTable
public import NcCubic.PaperFermatStack
public import NcCubic.PaperFixedImages
public import Mathlib.Data.Set.Card

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Nine
open AlgebraicGeometry Symmetry ProjectiveAut StackQuotient
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

abbrev Component := Table.Component 7

def index := componentEquiv (by decide : 5 ≤ 9)

def kind (Z : Component) : Multiset ℕ := sizes (index.symm Z)

def Four (Z : Component) : Prop := Table.rank (by decide : 3 ≤ 7) Z = 4

theorem kind_index (ρ : Partition 9) : kind (index ρ) = sizes ρ :=
  congrArg sizes (index.symm_apply_apply ρ)

theorem four_iff (Z : Component) :
    Four Z ↔ kind Z = {3,6} ∨ kind Z = {4,5} := by
  obtain ⟨ρ,rfl⟩ := index.surjective Z
  have hr : Four (index ρ) ↔ count ρ = 2 := by
    change 2 * count (index.symm (index ρ)) = 4 ↔ _
    rw [index.symm_apply_apply]
    omega
  rw [hr,kind_index]
  constructor
  · intro hc
    let B := owner ρ 0
    have hl := part_large ρ B
    have hu : 3 ≤ (B.valᶜ).card := (distinguished 0 ⟨ρ,hc⟩).property.2.2
    rw [Finset.card_compl,Fintype.card_fin] at hu
    have he : B.val.card = 3 ∨ B.val.card = 4 ∨ B.val.card = 5 ∨ B.val.card = 6 := by omega
    rw [sizes_of_part ρ hc B]
    rcases he with h | h | h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr (Multiset.pair_comm _ _)
    · exact .inl (Multiset.pair_comm _ _)
  rintro (h | h) <;> rw [← size_count,h] <;> simp

theorem different : ({3,6} : Multiset ℕ) ≠ {4,5} := by
  intro h
  have hm : 3 ∈ ({3,6} : Multiset ℕ) := by simp
  rw [h] at hm
  simp at hm

theorem kind_count (a : ℕ) (ha : 3 ≤ a) (h : 2*a < 9) :
    Nat.card {Z : Component // kind Z = {a,9-a}} = Nat.choose 9 a := by
  let e : {ρ : Partition 9 // sizes ρ = {a,9-a}} ≃ {Z : Component // kind Z = {a,9-a}} :=
    Equiv.subtypeEquiv index (fun ρ => by rw [kind_index])
  exact (Nat.card_congr e.symm).trans (unequal_count ha h)

theorem counts :
    Nat.card {Z : Component // Four Z} = 210 ∧
    Nat.card {Z : Component // kind Z = {3,6}} = 84 ∧
    Nat.card {Z : Component // kind Z = {4,5}} = 126 := by
  have h₁ : Table.countAt 9 2 = 210 := by decide
  exact ⟨(Table.rank_count (by decide : 3 ≤ 7) 2).trans
    ((Table.countAt_eq 9 2).symm.trans h₁),
    (kind_count 3 (by decide) (by decide)).trans (by decide),
    (kind_count 4 (by decide) (by decide)).trans (by decide)⟩

variable {C : BigFppfSite.{0}} (H : Suitable C (presentation (equation 9) (Nat.succ_pos 8)))

def project (Z : Component) : ↥(irreducibleComponents H.points) :=
  stackComponents (equation 9) H ⟦Z⟧

theorem project_image (Z : Component) : (project H Z).val = H.atlas '' Z.val := rfl

theorem project_eq (Z W : Component) : project H Z = project H W ↔ kind Z = kind W := by
  obtain ⟨ρ,rfl⟩ := index.surjective Z
  obtain ⟨τ,rfl⟩ := index.surjective W
  rw [← Subtype.val_injective.eq_iff,project_image,project_image,stack_image_iff (equation 9) H,
    kind_index,kind_index]
  refine (orbit_iff (by decide : 5 ≤ 9) ρ τ).trans ?_
  exact ⟨fun h => congrArg (fun p : Shapes 9 => p.val.parts) h,
    fun h => Subtype.ext (Nat.Partition.ext h)⟩

theorem stack_fibres :
    ∃ A B : ↥(irreducibleComponents H.points), A ≠ B ∧
      project H '' {Z : Component | Four Z} = {A,B} ∧
      (∀ Z, project H Z = A ↔ kind Z = {3,6}) ∧
      (∀ Z, project H Z = B ↔ kind Z = {4,5}) ∧
      Nat.card {Z : Component // project H Z = A} = 84 ∧
      Nat.card {Z : Component // project H Z = B} = 126 := by
  have hA : 0 < Nat.card {Z : Component // kind Z = {3,6}} := by rw [counts.2.1]; decide
  have hB : 0 < Nat.card {Z : Component // kind Z = {4,5}} := by rw [counts.2.2]; decide
  obtain ⟨⟨A,ha⟩⟩ := (Nat.card_pos_iff.mp hA).1
  obtain ⟨⟨B,hb⟩⟩ := (Nat.card_pos_iff.mp hB).1
  have he (Z : Component) : project H Z = project H A ↔ kind Z = {3,6} := by
    rw [project_eq,ha]
  have hf (Z : Component) : project H Z = project H B ↔ kind Z = {4,5} := by
    rw [project_eq,hb]
  refine ⟨project H A,project H B,?_,?_,he,hf,?_,?_⟩
  · exact fun h => different (ha.symm.trans ((hf A).mp h))
  · ext W
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      exact ((four_iff Z).mp hZ).imp (he Z).mpr (hf Z).mpr
    rintro (rfl | rfl)
    · exact ⟨A,(four_iff A).mpr (.inl ha),rfl⟩
    · exact ⟨B,(four_iff B).mpr (.inr hb),rfl⟩
  · exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) he)).trans counts.2.1
  · exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hf)).trans counts.2.2

theorem stack_count : (project H '' {Z : Component | Four Z}).ncard = 2 := by
  obtain ⟨A,B,h,he,-⟩ := stack_fibres H
  rw [he,Set.ncard_pair h]

end NcCubic.Paper.Fermat.Nine
