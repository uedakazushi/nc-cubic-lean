/- Compute the 2-pullback along the inclusion of the strict full
subcategory cut out by the essential image. -/
module
public import NcCubic.PolarRelativeImageIso

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

variable (a : Model (quotientStack X)) (c : Model (quotientStack Z))
    (b : Model (quotientStack Y)) (d : Model (quotientStack W))
    {i : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {f : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}

theorem image_square
    (hf : (b.leg c (quotientStackMap g)).toFunctor.Full)
    (hg : (b.leg c (quotientStackMap g)).toFunctor.Faithful)
    (s : StackSquare i p f g) :
    Square (d.mor a (quotientStackMap i))
      (d.mor b (quotientStackMap p) ≫ toImage (b.mor c (quotientStackMap g)))
      (a.mor c (quotientStackMap f)) (imageInclusion (b.mor c (quotientStackMap g))) := by
  let j := b.mor c (quotientStackMap g)
  let b' := b.replace (U := imageCFG j) (imageOver j hf hg).symm
  have t := gerbe_square a c b' d s
  exact t.leg (imageIso j hf hg)

end NcCubic.Paper.RelativeFibre.Descent
