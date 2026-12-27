/- The identity arrows split the projection of the outgoing arrows
onto the slice. This proves local Noetherianity on the slice even
though the construction does not assert quasi-compactness of it. -/
module
public import NcCubic.StackQuotientSlicePoints
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
    {D Z : Over S} {a : D ⟶ G.arrows} {b : D ⟶ Z} {i : Z ⟶ G.objects}
    (h : IsPullback a b G.source i)

include h in
theorem slice_section : ∃ j : Z ⟶ D, j ≫ b = 𝟙 Z := by
  have w : (i ≫ G.identity) ≫ G.source = 𝟙 Z ≫ i := by
    rw [Category.assoc,G.source_identity,Category.comp_id,Category.id_comp]
  exact ⟨_,h.lift_snd _ _ w⟩

include h in
theorem slice_surjective : Surjective b.left := by
  obtain ⟨j,hj⟩ := slice_section h
  constructor
  intro z
  exact ⟨j.left z,by rw [← Scheme.Hom.comp_apply,← Over.comp_left,hj]; rfl⟩

include h in
theorem slice_noetherian [IsLocallyNoetherian G.objects.left]
    (hf : Etale (a ≫ G.target).left) : IsLocallyNoetherian Z.left := by
  have : IsLocallyNoetherian D.left :=
    LocallyOfFiniteType.isLocallyNoetherian (a ≫ G.target).left
  obtain ⟨j,hj⟩ := slice_section h
  have : LocallyOfFiniteType (j.left ≫ b.left) := by
    rw [← Over.comp_left,hj,Over.id_left]
    infer_instance
  have := locallyOfFiniteType_of_comp j.left b.left
  exact LocallyOfFiniteType.isLocallyNoetherian j.left

end NcCubic.Paper.StackQuotient.Dim
