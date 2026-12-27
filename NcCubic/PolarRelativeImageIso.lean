/- Pullback along a fully faithful morphism can be computed along
the literal inclusion of its essential image. The map on the other
leg is unchanged. -/
module
public import NcCubic.PolarRelativeEssentialImage
public import NcCubic.PolarRelativeVia
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CospanReindex

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Bicategory CatFiberedInGroupoids

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
section
variable {W X Y Z : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    {i : W ⟶ X} {p : W ⟶ Y} {q : X ⟶ Z} {g g' : Y ⟶ Z}

theorem Square.leg (h : Square i p q g) (e : g ≅ g') :
    Square i p q g' := by
  obtain ⟨u,⟨hu⟩⟩ := h
  exact ⟨_,⟨isTwoFibreProduct_reindexSnd e hu⟩⟩

abbrev imageOver (g : Y ⟶ Z) (hf : g.hom.toFunctor.Full) (hg : g.hom.toFunctor.Faithful) :
    StacksRepresentableCFG.EquivalenceOver Y.val.p (imageCFG g).val.p :=
  StacksRepresentableCFG.equivalenceOverOfIsEquivalence Y.property (imageCFG g).property
    (toEssImageBased g).toFunctor (toEssImageBased g).w
    (isEquivalence_toEssImageBased g hf hg)

abbrev toImage (g : Y ⟶ Z) : Y ⟶ imageCFG g :=
  InducedBicategory.mkHom (toEssImageBased g)

def imageIso (g : Y ⟶ Z) (hf : g.hom.toFunctor.Full) (hg : g.hom.toFunctor.Faithful) :
    StackQuotient.Charts.via (Y := imageCFG g)
        (imageOver g hf hg).symm.toBasedEquivalence g ≅ imageInclusion g :=
  InducedBicategory.isoMk (rightIso (imageEquiv g hf hg).counitIso (imageInclusion g).hom)

end

end NcCubic.Paper.RelativeFibre.Descent
