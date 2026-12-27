/- Multiplying an irreducible affine complex scheme by Gm adds one
to its Krull dimension. We use the nonempty open immersion into the
affine line over the same base. -/
module
public import NcCubic.PaperRelativePGLLine
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit
variable {W X : Scheme.{0}}

theorem dimension_open {m : W ⟶ Base} [LocallyOfFiniteType m]
    [IrreducibleSpace W] (i : X ⟶ W) [IsOpenImmersion i] [Nonempty X] :
    topologicalKrullDim X = topologicalKrullDim W := by
  rw [i.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (topologicalKrullDim_eq_of_isOpen ℂ W m _ i.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _)).symm

theorem scale_dimension {m : W ⟶ Base} [IsAffine W] [LocallyOfFiniteType m]
    [IrreducibleSpace W] {p : X ⟶ units.left} {q : X ⟶ W} (h : IsPullback p q units.hom m) :
    topologicalKrullDim X = topologicalKrullDim W + 1 := by
  let Y := pullback line.hom m
  let v := pullback.fst line.hom m
  let u := pullback.snd line.hom m
  let j : X ⟶ Y := pullback.lift (p ≫ unitsIncl.left) q (by rw [Category.assoc,Over.w,h.w])
  have s : IsPullback v u line.hom m := .of_hasPullback _ _
  have hs : IsPullback p j unitsIncl.left v := by
    refine IsPullback.of_bot ?_ (by dsimp only [j,v]; rw [pullback.lift_fst]) s
    dsimp only [j,u]
    rw [pullback.lift_snd,Over.w]
    exact h
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hs units_open
  have : GeometricallyIrreducible q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) h units_geometric
  have : Nonempty X := q.surjective.nonempty
  have := line_geometric
  have := line_smooth
  have := SmoothOfRelativeDimension.smooth 1 line.hom
  have : IrreducibleSpace Y := GeometricallyIrreducible.irreducibleSpace u u.isOpenMap
  exact (dimension_open (m := u ≫ m) j).trans (line_dimension s.flip)

end NcCubic.Paper.RelativePGL
