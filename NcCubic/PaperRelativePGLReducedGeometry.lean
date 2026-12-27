/- Scheme-level geometric properties of the reduced rank strata in
the projective and the framed presentations. -/
module
public import NcCubic.PaperRelativePGLReducedStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions RelativeFibre Stacks.Groupoids
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem unramified_of_full {G H : GroupoidScheme Base} {f : G.Hom H}
    (h : FullyFaithful f) (hs : Smooth G.source.left)
    (hu : FormallyUnramified (pair H).left) : Unramified (absolutePair G) := by
  unfold FullyFaithful at h
  exact absolute_unramified G hs (MorphismProperty.of_isPullback (P := @FormallyUnramified)
    (h.map (Over.forget Base)) hu)

variable {N : ℕ} [NeZero N] (hN : 0 < N) (i : Index N) (h3 : 3 ≤ N)

theorem projective_unramified : Unramified (absolutePair (pglAction hN i h3).groupoid) :=
  unramified_of_full (projective_full hN i h3) (source_smooth hN _) (pair_unramified hN)

theorem framed_unramified : Unramified (absolutePair (weightedAction hN i h3).groupoid) :=
  unramified_of_full (weighted_full hN i h3) (RelativeScheme.source_smooth hN _)
    (RelativeScheme.pair_unramified hN)

theorem projective_finite : FiniteBase (projective hN i) := finite _ _ (pairs_finite hN)

theorem framed_finite : FiniteBase (framed hN i) := finite _ _ (total_finite hN)

structure Geometry : Prop where
  projectiveImmersion : IsImmersion (inclusion hN i).left
  projectiveReduced : IsReduced (projective hN i).left
  projectiveIntegral : AlgebraicGeometry.IsIntegral (projective hN i).left
  projectiveFinite : FiniteBase (projective hN i)
  projectiveRange : Set.range (inclusion hN i).left = rankPiece hN i
  projectiveDimensionEq : topologicalKrullDim (projective hN i).left =
    (projectiveDimension N (count i) : WithBot ℕ∞)
  framedImmersion : IsImmersion (framedIncl hN i).left
  framedReduced : IsReduced (framed hN i).left
  framedIntegral : AlgebraicGeometry.IsIntegral (framed hN i).left
  framedFinite : FiniteBase (framed hN i)
  framedRange : Set.range (framedIncl hN i).left = (pairMap hN).left ⁻¹' rankPiece hN i
  framedPiece : space hN '' Set.range (framedIncl hN i).left = piece i
  framedDimensionEq : topologicalKrullDim (framed hN i).left =
    (pairDimension N (count i) : WithBot ℕ∞)
  framePullback : IsPullback (framedIncl hN i).left (frameMap hN i).left
    (pairMap hN).left (inclusion hN i).left
  frameRelative : SmoothOfRelativeDimension 1 (frameMap hN i).left
  frameGeometric : GeometricallyIrreducible (frameMap hN i).left
  stableLocus : Stable (rankPiece hN i) (projectivePairAction hN)
  projectiveSource : SmoothOfRelativeDimension (N^2 - 1) (pglAction hN i h3).groupoid.source.left
  framedSource : SmoothOfRelativeDimension (N^2) (weightedAction hN i h3).groupoid.source.left
  projectiveArrows : IsReduced (pglAction hN i h3).groupoid.arrows.left
  framedArrows : IsReduced (weightedAction hN i h3).groupoid.arrows.left
  projectiveUnramified : Unramified (absolutePair (pglAction hN i h3).groupoid)
  framedUnramified : Unramified (absolutePair (weightedAction hN i h3).groupoid)
  projectiveCartesian : SourceCartesian (pglInclusion hN i h3).hom
  framedCartesian : SourceCartesian (weightedInclusion hN i h3).hom
  projectiveFull : FullyFaithful (pglInclusion hN i h3).hom
  framedFull : FullyFaithful (weightedInclusion hN i h3).hom
  comparisonFull : FullyFaithful (compare hN i h3).hom
  comparisonCartesian : Cartesian (compare hN i h3).hom (weightedInclusion hN i h3).hom
    (pglInclusion hN i h3).hom (pairFraming hN).comparison.hom
  dimension : (projectiveDimension N (count i) : ℤ) - ((N^2 - 1 : ℕ) : ℤ) =
    relativeDim N (count i)

theorem geometry : Geometry hN i h3 where
  projectiveImmersion := inferInstance
  projectiveReduced := inferInstance
  projectiveIntegral := by
    have := projective_irreducible hN i h3
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  projectiveFinite := projective_finite hN i
  projectiveRange := projective_range hN i
  projectiveDimensionEq := projective_dimension hN i h3
  framedImmersion := inferInstance
  framedReduced := inferInstance
  framedIntegral := by
    have := framed_irreducible hN i h3
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  framedFinite := framed_finite hN i
  framedRange := framed_range hN i
  framedPiece := framed_piece hN i
  framedDimensionEq := framed_dimension hN i
  framePullback := frame_square_left hN i
  frameRelative := frame_relative hN i
  frameGeometric := frame_geometric hN i
  stableLocus := stable hN i h3
  projectiveSource := source_dimension hN _
  framedSource := source_relative hN _
  projectiveArrows := arrows_reduced _ _ _ _ _
  framedArrows := arrows_reduced _ _ _ _ _
  projectiveUnramified := projective_unramified hN i h3
  framedUnramified := framed_unramified hN i h3
  projectiveCartesian := projective_source hN i h3
  framedCartesian := weighted_source hN i h3
  projectiveFull := projective_full hN i h3
  framedFull := weighted_full hN i h3
  comparisonFull := comparison_full hN i h3
  comparisonCartesian := presentations hN i h3
  dimension := dimension_formula h3 i

end NcCubic.Paper.RelativePGL.Stratum
