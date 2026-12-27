/- A smooth surjection of constant relative dimension shifts Krull
dimension by this integer, also over a locally closed subset of the base.
Apply Stacks 0AFF to the pullback to its reduced induced structure. -/
module
public import NcCubic.StackQuotientLocalDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.ReducedInducedLocallyClosed
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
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

open Stacks.ZariskiAndSeparation.ReducedInducedLocallyClosed

theorem smooth_preimage_locallyClosed {T : Set Y} (ht : IsLocallyClosed T) :
    topologicalKrullDim (f ⁻¹' T) = topologicalKrullDim T + n := by
  let i := reducedInducedInclusion T ht
  have hi : Set.range i = T := by
    change Set.range ((reducedInducedIdealSheaf T ht).subschemeι ≫ (reducedInducedOpen T ht).ι) = T
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      reducedInducedIdealSheaf,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    change Subtype.val '' (Subtype.val ⁻¹' T : Set (coborder T)) = T
    rw [Set.image_preimage_eq_inter_range,Subtype.range_val,Set.inter_eq_left.mpr subset_coborder]
  have : IsImmersion i := inferInstanceAs (IsImmersion
    ((reducedInducedIdealSheaf T ht).subschemeι ≫ (reducedInducedOpen T ht).ι))
  let a := pullback.fst f i
  have ha : Set.range a = f ⁻¹' T := by rw [Scheme.Pullback.range_fst,hi]
  let u := a.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ha)
  let v := i.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hi)
  have : IsLocallyNoetherian (reducedInducedScheme T ht) :=
    LocallyOfFiniteType.isLocallyNoetherian i
  rw [← u.isHomeomorph.topologicalKrullDim_eq,← v.isHomeomorph.topologicalKrullDim_eq]
  exact smooth_dimension n (pullback.snd f i)

theorem smooth_preimage {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim (f ⁻¹' T) = topologicalKrullDim T + n :=
  smooth_preimage_locallyClosed n f ht.isLocallyClosed

end NcCubic.Paper.StackQuotient.Dim
