/- Both required 2-fibre products, with the literal stack of a
scheme for every represented term. -/
module
public import NcCubic.PolarRelativeSliceSquare
public import NcCubic.PolarRelativeModelSquares

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme
open Descent (Model Square AlgebraicSquare throughAtlas)
attribute [local instance] autGrp ptGrp
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}

namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (a : Model (quotientStack h.pair.realization))
    (c : Model (quotientStack h.cubic.realization))

theorem point_scheme_square :
    Square (throughAtlas (h.poisson F) h.pair (schemeToPair F hN).hom a)
      (schemeFibredCategoryMap C Base h.cubic.base
        (schemeSiteMap C h.cubic.base (h.poisson F).objects h.base.objects
          (toPoint (ProjectiveAut.Poisson F))))
      (a.mor c h.forgetful)
      (throughAtlas h.base h.cubic (schemeToCubic F hN).hom c) := by
  obtain ⟨hu⟩ := h.point_fibre F
  obtain ⟨e'⟩ := h.pointComparison_second F
  exact Descent.slice_square (h.poisson F) h.pair h.base h.cubic a c
    (schemeToPair F hN).hom (schemeToPoint (ProjectiveAut.Poisson F)).hom
    (RelativeScheme.forget hN).hom (schemeToCubic F hN).hom
    (h.pointComparison F) hu (h.pointComparison_first F) e'

variable (ha : IsAlgebraicStack.{0,0} C Base h.cubic.base a.small)
    (hc : IsAlgebraicStack.{0,0} C Base h.cubic.base c.small)

def algebraicPoint : schemeStack.{0,0} C Base h.cubic.base h.base.objectSite ⟶
    c.algebraic hc :=
  Bicategory.InducedBicategory.mkHom (throughAtlas h.base h.cubic (schemeToCubic F hN).hom c)

def algebraicInclusion : schemeStack.{0,0} C Base h.cubic.base (h.poisson F).objectSite ⟶
    a.algebraic ha :=
  Bicategory.InducedBicategory.mkHom
    (throughAtlas (h.poisson F) h.pair (schemeToPair F hN).hom a)

def structureMap : schemeStack.{0,0} C Base h.cubic.base (h.poisson F).objectSite ⟶
    schemeStack.{0,0} C Base h.cubic.base h.base.objectSite :=
  Bicategory.InducedBicategory.mkHom (schemeFibredCategoryMap C Base h.cubic.base
    (schemeSiteMap C h.cubic.base (h.poisson F).objects h.base.objects
      (toPoint (ProjectiveAut.Poisson F))))

theorem point_algebraic_square :
    AlgebraicSquare (h.algebraicInclusion F a ha) (h.structureMap F)
      (a.stackLeg c h.forgetful ha hc) (h.algebraicPoint F c hc) :=
  Descent.algebraic_square _ _ _ _ (h.point_scheme_square F a c)

theorem gerbe_algebraic_square (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization))
    (hb : IsAlgebraicStack.{0,0} C Base h.cubic.base b.small)
    (hd : IsAlgebraicStack.{0,0} C Base h.cubic.base d.small) :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN))
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      AlgebraicSquare (d.stackLeg a (stackMap (h.fixed F) h.pair i) hd ha)
        (d.stackLeg b (stackMap (h.fixed F) (h.residual F) p) hd hb)
        (a.stackLeg c h.forgetful ha hc) (b.stackLeg c (h.residualMap F) hb hc) := by
  obtain ⟨i,p,s,hi,hp,hs⟩ := h.gerbe_model_square F a c b d
  exact ⟨i,p,s,hi,hp,Descent.algebraic_square _ _ _ _ hs⟩

end Sites
end NcCubic.Paper.RelativeFibre
