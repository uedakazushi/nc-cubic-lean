/- The reduced exact-rank locus in the projective scheme of pairs,
and its pullback to the space with a chosen cubic generator.
Their actual scheme dimensions differ by one. -/
module
public import NcCubic.PaperRelativePGLReducedChange
public import NcCubic.PaperRelativePGLComponentDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit
open RelativeScheme Relative FermatDimensions
variable {N : ℕ} [NeZero N] (hN : 0 < N) (i : Index N)

abbrev projective := obj (X := Pairs N) (rankPiece hN i) (rankPiece_locallyClosed hN i)
abbrev inclusion := incl (X := Pairs N) (rankPiece hN i) (rankPiece_locallyClosed hN i)
abbrev framed := preimage (rankPiece hN i) (rankPiece_locallyClosed hN i) (pairMap hN)
abbrev framedIncl := preIncl (rankPiece hN i) (rankPiece_locallyClosed hN i) (pairMap hN)
abbrev frameMap := change (rankPiece hN i) (rankPiece_locallyClosed hN i) (pairMap hN)

theorem frame_square :
    IsPullback (framedIncl hN i) (frameMap hN i) (pairMap hN) (inclusion hN i) := by
  have := pair_smooth_dimension hN
  exact change_pullback _ _ _ (SmoothOfRelativeDimension.smooth 1 _)

theorem frame_square_left : IsPullback (framedIncl hN i).left (frameMap hN i).left
    (pairMap hN).left (inclusion hN i).left :=
  (frame_square hN i).map (Over.forget Base)

theorem frame_relative : SmoothOfRelativeDimension 1 (frameMap hN i).left :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) (frame_square_left hN i)
    (pair_smooth_dimension hN)

theorem frame_geometric : GeometricallyIrreducible (frameMap hN i).left :=
  MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) (frame_square_left hN i)
    (pair_geometric hN)

theorem projective_range : Set.range (inclusion hN i).left = rankPiece hN i :=
  range_incl _ _

theorem framed_range :
    Set.range (framedIncl hN i).left = (pairMap hN).left ⁻¹' rankPiece hN i :=
  range_incl _ _

theorem framed_piece : space hN '' Set.range (framedIncl hN i).left = piece i := by
  rw [framed_range,Homeomorph.image_eq_preimage_symm,← Set.preimage_comp]
  exact rankPiece_preimage hN i

theorem framed_dimension :
    topologicalKrullDim (framed hN i).left = (pairDimension N (count i) : WithBot ℕ∞) := by
  let e := (framedIncl hN i).left.isEmbedding.toHomeomorph
  let u := (space hN).image (Set.range (framedIncl hN i).left)
  rw [e.isHomeomorph.topologicalKrullDim_eq,u.isHomeomorph.topologicalKrullDim_eq,
    framed_piece,piece_dimension]

theorem projective_irreducible (h3 : 3 ≤ N) : IrreducibleSpace (projective hN i).left :=
  irreducible _ _ (rankPiece_irreducible hN h3 i)

theorem framed_irreducible (h3 : 3 ≤ N) : IrreducibleSpace (framed hN i).left := by
  have := projective_irreducible hN i h3
  have := frame_geometric hN i
  have := frame_relative hN i
  have := SmoothOfRelativeDimension.smooth 1 (frameMap hN i).left
  exact GeometricallyIrreducible.irreducibleSpace _ (frameMap hN i).left.isOpenMap

theorem projective_dimension (h3 : 3 ≤ N) :
    topologicalKrullDim (projective hN i).left =
      (projectiveDimension N (count i) : WithBot ℕ∞) := by
  have := projective_irreducible hN i h3
  have := (pairs_finite hN).1
  have e := (pairFraming hN).base_change_dimension (pairCoordinates hN) (inclusion hN i).left
  have he := (frame_square_left hN i).isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  apply ENat.WithBot.add_one_cancel.mp
  rw [← e,← he,framed_dimension,projectiveDimension,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (pair_positive h3 i)]

end NcCubic.Paper.RelativePGL.Stratum
