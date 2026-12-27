/- A smooth surjection of constant relative dimension shifts Krull
dimension by this integer, also over any closed subset of the base.
Apply Stacks 0AFF to the pullback to its reduced induced structure. -/
module
public import NcCubic.StackQuotientLocalDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothDimensionFormula
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleFibreSupportDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] (n : ℕ) (f : X ⟶ Y)
    [SmoothOfRelativeDimension n f] [Surjective f]

include f in
theorem smooth_dimension :
    topologicalKrullDim X = topologicalKrullDim Y + n := by
  have := SmoothOfRelativeDimension.smooth n f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply global_of_local n f f.surjective
  intro x
  rw [topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth f x,
    fiberDimensionAt_eq_of_smoothOfRelativeDimension f n x]

theorem smooth_preimage {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim (f ⁻¹' T) = topologicalKrullDim T + n := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨T,ht⟩ : Closeds Y)
  have hi : Set.range I.subschemeι = T := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  let a := pullback.fst f I.subschemeι
  have ha : Set.range a = f ⁻¹' T := by rw [Scheme.Pullback.range_fst,hi]
  let u := (IsClosedImmersion.isClosedEmbedding a).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ha)
  let v := (IsClosedImmersion.isClosedEmbedding I.subschemeι).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hi)
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  rw [← u.isHomeomorph.topologicalKrullDim_eq,← v.isHomeomorph.topologicalKrullDim_eq]
  exact smooth_dimension n (pullback.snd f I.subschemeι)

end NcCubic.Paper.StackQuotient.Dim
