/- Components under a quotient. It suffices to control saturation of
components, which is weaker than describing every fibre pointwise. -/
module
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public noncomputable section
namespace NcCubic.Paper.ComponentOrbit
open TopologicalSpace Topology
variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  (a : G →* (X ≃ₜ X)) (q : X → Y)

def orbit : Setoid (irreducibleComponents X) where
  r C D := ∃ g, a g '' C.val = D.val
  iseqv := by
    constructor
    · intro C
      exact ⟨1,by rw [map_one]; exact Set.image_id _⟩
    · rintro C D ⟨g,hg⟩
      exact ⟨g⁻¹,by rw [map_inv,← hg]; exact (a g).toEquiv.symm_image_image _⟩
    · rintro C D E ⟨g,hg⟩ ⟨h,hh⟩
      refine ⟨h*g,?_⟩
      rw [map_mul,← hh,← hg,Set.image_image]
      rfl

theorem translate (C : irreducibleComponents X) (g : G) :
    a g '' C.val ∈ irreducibleComponents X := by
  rw [Homeomorph.image_eq_preimage_symm]
  apply preimage_mem_irreducibleComponents C.property (a g).symm.isOpenEmbedding
  rw [(a g).symm.surjective.range_eq,Set.inter_univ]
  exact C.property.1.nonempty

def Saturation : Prop := ∀ C : irreducibleComponents X,
  q ⁻¹' (q '' C.val) = ⋃₀ Set.range (fun g : G => a g '' C.val)

omit [TopologicalSpace Y] in
theorem saturation_of_fibres (hf : ∀ x y, q x = q y ↔ ∃ g, a g x = y) :
    Saturation a q := by
  intro C
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨g,rfl⟩ := (hf x y).mp he
    exact ⟨_,⟨g,rfl⟩,x,hx,rfl⟩
  · rintro ⟨_,⟨g,rfl⟩,x,hx,rfl⟩
    exact ⟨x,hx,(hf _ _).mpr ⟨g,rfl⟩⟩

variable (hs : Saturation a q) (hq : IsQuotientMap q) [NoetherianSpace X]

theorem finite_translates (C : irreducibleComponents X) :
    (Set.range (fun g : G => a g '' C.val)).Finite :=
  NoetherianSpace.finite_irreducibleComponents.subset (by
    rintro _ ⟨g,rfl⟩
    exact translate a C g)

include hs hq in
theorem closed_image (C : irreducibleComponents X) : IsClosed (q '' C.val) := by
  rw [← hq.isCoinducing.isClosed_preimage,hs C]
  apply (finite_translates a C).isClosed_sUnion
  rintro _ ⟨g,rfl⟩
  exact isClosed_of_mem_irreducibleComponents _ (translate a C g)

omit [TopologicalSpace Y] in
include hs in
theorem image_le (C D : irreducibleComponents X) :
    q '' C.val ⊆ q '' D.val ↔ (orbit a).r D C := by
  constructor
  · intro h
    refine mem_of_subset_sUnion_irreducibleComponents _ C.property _ (finite_translates a D)
      (by rintro _ ⟨g,rfl⟩; exact translate a D g) ?_
    rw [← hs D]
    exact Set.image_subset_iff.mp h
  · rintro ⟨g,hg⟩
    rw [Set.image_subset_iff,hs D,← hg]
    exact Set.subset_sUnion_of_mem (Set.mem_range_self g)

omit [TopologicalSpace Y] in
include hs in
theorem image_eq (C D : irreducibleComponents X) :
    q '' C.val = q '' D.val ↔ (orbit a).r C D :=
  ⟨fun h => (image_le a q hs D C).mp h.ge,fun h =>
    Set.Subset.antisymm ((image_le a q hs C D).mpr ((orbit a).symm h))
      ((image_le a q hs D C).mpr h)⟩

include hs hq in
theorem contained (Z : Set Y) (hz : IsIrreducible Z) :
    ∃ C : irreducibleComponents X, Z ⊆ q '' C.val := by
  let S := Set.image q '' irreducibleComponents X
  have hf : S.Finite := NoetherianSpace.finite_irreducibleComponents.image _
  obtain ⟨W,hW,he⟩ := isIrreducible_iff_sUnion_isClosed.mp hz hf.toFinset
    (by
      intro W hW
      obtain ⟨C,hC,rfl⟩ := hf.mem_toFinset.mp hW
      exact closed_image a q hs hq ⟨C,hC⟩)
    (by
      rw [hf.coe_toFinset]
      intro y _
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact ⟨_,⟨_,irreducibleComponent_mem_irreducibleComponents x,rfl⟩,x,
        mem_irreducibleComponent,rfl⟩)
  obtain ⟨C,hC,rfl⟩ := hf.mem_toFinset.mp hW
  exact ⟨⟨C,hC⟩,he⟩

include hs hq in
theorem image_component (C : irreducibleComponents X) :
    q '' C.val ∈ irreducibleComponents Y := by
  refine ⟨C.property.1.image q hq.continuous.continuousOn,?_⟩
  intro Z hz hz'
  obtain ⟨D,hD⟩ := contained a q hs hq Z hz
  exact hD.trans (image_eq a q hs D C |>.mpr ((image_le a q hs C D).mp
    (Set.Subset.trans hz' hD))).le

def componentMap (hs : Saturation a q) (hq : IsQuotientMap q) :
    irreducibleComponents X → irreducibleComponents Y :=
  fun C => ⟨_,image_component a q hs hq C⟩

def equiv (hs : Saturation a q) (hq : IsQuotientMap q) :
    Quotient (orbit a) ≃ irreducibleComponents Y :=
  Equiv.ofBijective (Quotient.lift (componentMap a q hs hq) (fun C D h =>
    Subtype.ext ((image_eq a q hs C D).mpr h))) (by
      constructor
      · intro C D
        induction C using Quotient.inductionOn with | _ C =>
        induction D using Quotient.inductionOn with | _ D =>
        intro h
        exact Quotient.sound ((image_eq a q hs C D).mp (congrArg Subtype.val h))
      · rintro ⟨Z,hZ⟩
        obtain ⟨C,hC⟩ := contained a q hs hq Z hZ.1
        exact ⟨⟦C⟧,Subtype.ext (Set.Subset.antisymm
          (hZ.2 (image_component a q hs hq C).1 hC) hC)⟩)

end NcCubic.Paper.ComponentOrbit
