/- Both 2-fibres as universal squares in the bicategory of
algebraic stacks for the original projective quotient. -/
module
public import NcCubic.PolarRelativeAlgebraicFibres
public import NcCubic.PolarRelativePGLGerbe

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false


open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (F : Equation (n+1) ℂ)
open Descent (Model Square AlgebraicSquare throughAtlas)
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))

theorem point_scheme_square :
    Square (throughAtlas (h.poisson F) s.pair (pair F hN) a)
      (schemeFibredCategoryMap C Base s.cubic.base
        (schemeSiteMap C s.cubic.base (h.poisson F).objects h.base.objects
          (toPoint (Poisson F))))
      (a.mor c s.forget)
      (throughAtlas h.base s.cubic (cubic F hN) c) := by
  obtain ⟨hu⟩ := point_fibre s h F
  obtain ⟨e'⟩ := pointComparison_second s h F
  exact Descent.slice_square (h.poisson F) s.pair h.base s.cubic a c
    (pair F hN) (schemeToPoint (Poisson F)).hom
    (forgetProjective hN).hom (cubic F hN)
    (pointComparison s h F) hu (pointComparison_first s h F) e'

variable (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)

def algebraicPoint : schemeStack.{0,0} C Base s.cubic.base h.base.objectSite ⟶
    c.algebraic hc :=
  Bicategory.InducedBicategory.mkHom (throughAtlas h.base s.cubic (cubic F hN) c)

def algebraicInclusion : schemeStack.{0,0} C Base s.cubic.base (h.poisson F).objectSite ⟶
    a.algebraic ha :=
  Bicategory.InducedBicategory.mkHom
    (throughAtlas (h.poisson F) s.pair (pair F hN) a)

theorem point_algebraic_square :
    AlgebraicSquare (algebraicInclusion s h F a ha) (h.structureMap F)
      (a.stackLeg c s.forget ha hc) (algebraicPoint s h F c hc) :=
  Descent.algebraic_square _ _ _ _ (point_scheme_square s h F a c)

theorem gerbe_algebraic_square (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization))
    (hb : IsAlgebraicStack.{0,0} C Base s.cubic.base b.small)
    (hd : IsAlgebraicStack.{0,0} C Base s.cubic.base d.small) :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      AlgebraicSquare (d.stackLeg a (stackMap (h.fixed F) s.pair i) hd ha)
        (d.stackLeg b (stackMap (h.fixed F) (h.residual F) p) hd hb)
        (a.stackLeg c s.forget ha hc) (b.stackLeg c (residualMap s h F) hb hc) := by
  obtain ⟨i,p,e,hi,hp,hs⟩ := gerbe_square s h F
  exact ⟨i,p,e,hi,hp,Descent.algebraic_square _ _ _ _ (Descent.gerbe_square a c b d hs)⟩

end Projective
end NcCubic.Paper.RelativeFibre
