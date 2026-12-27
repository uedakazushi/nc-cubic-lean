/- The functors on quotient stacks form a cartesian square.
In addition to the equivalence with the actual 2-product, we record
the 2-isomorphisms identifying the two projections. -/
module
public import NcCubic.PolarRelativeProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


def StackSquare (f : GroupoidInAlgebraicSpaces.Hom W X)
    (p : GroupoidInAlgebraicSpaces.Hom W Y) (q : GroupoidInAlgebraicSpaces.Hom X Z)
    (g : GroupoidInAlgebraicSpaces.Hom Y Z) : Prop :=
  ∃ e : quotientStack W ⥤ᵇ product (quotientStackMap q) (quotientStackMap g),
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver (quotientStack W).p
      (product (quotientStackMap q) (quotientStackMap g)).p e.toFunctor) ∧
    Nonempty (e.comp (first _ _) ≅ quotientStackMap f) ∧
    Nonempty (e.comp (second _ _) ≅ quotientStackMap p)

variable {f : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {q : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}

theorem Squares.stack_square (s : Squares f p q g)
    (hq : IsPullback q.toGroupoidHom.mapArrows X.source.hom Z.source.hom
      q.toGroupoidHom.mapObjects) : StackSquare f p q g := by
  obtain ⟨e,he,α,hα⟩ := s.identifies hq
  refine ⟨e,he,?_,?_⟩
  · exact projection_iso (presents W) (presents X).target (presents X).stack
      (first (quotientStackMap q) (quotientStackMap g)) α hα
      (triangle f) (triangle_vertical f)
  · exact projection_iso (presents W) (presents Y).target (presents Y).stack
      (second (quotientStackMap q) (quotientStackMap g)) α hα
      (triangle p) (triangle_vertical p)

end NcCubic.Paper.RelativeFibre.Descent
