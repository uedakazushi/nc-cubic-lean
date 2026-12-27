/- Strict full image of a morphism of algebraic stacks, with its
canonical inclusion and the factorization of the original morphism. -/
module
public import NcCubic.PolarRelativeImageSquare
public import NcCubic.PolarRelativeAlgebraicSquare

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false


open CategoryTheory.Bicategory

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {Y Z : AlgebraicStacks.{0,0} C S hS} (g : Y ⟶ Z)
    (hi : IsAlgebraicStack.{0,0} C S hS (imageCFG g.hom).val)

abbrev imageStack : AlgebraicStacks.{0,0} C S hS := ⟨imageCFG g.hom,hi⟩

abbrev inclusion : imageStack g hi ⟶ Z := InducedBicategory.mkHom (imageInclusion g.hom)
abbrev factor : Y ⟶ imageStack g hi := InducedBicategory.mkHom (toImage g.hom)

theorem factor_inclusion : factor g hi ≫ inclusion g hi = g := rfl

theorem factor_equiv (hf : g.hom.hom.toFunctor.Full) (hg : g.hom.hom.toFunctor.Faithful) :
    (factor g hi).hom.hom.toFunctor.IsEquivalence :=
  CatFiberedInGroupoids.isEquivalence_toEssImageBased g.hom hf hg

end NcCubic.Paper.RelativeFibre.Descent
