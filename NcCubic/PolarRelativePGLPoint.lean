/- The fibre over the geometric point in the PGL quotient.
The comparison with the genuine 2-product has its prescribed
projections to both the pair stack and the point. -/
module
public import NcCubic.PolarRelativePGL
public import NcCubic.PolarRelativeStack
public import NcCubic.PaperRelativePGLStacks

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

abbrev geometricPoint := Descent.fromObject (realize h.base s.cubic (cubic F hN))
abbrev overPoint := Descent.product s.forget (geometricPoint s h F)

def pointComparison :
    liftedFibredCategory (h.poisson F).realization.objects ⥤ᵇ overPoint s h F :=
  (squares (h.poisson F) s.pair h.base s.cubic (point_square F hN)).objectComparison
    (discrete_arrows h.base)

theorem point_fibre :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (liftedFibredCategory (h.poisson F).realization.objects).p
      (overPoint s h F).p (pointComparison s h F).toFunctor) :=
  (squares (h.poisson F) s.pair h.base s.cubic (point_square F hN)).object_equiv
    (discrete_arrows h.base) (discrete_arrows (h.poisson F))
    (realize_source s.pair s.cubic (forgetProjective hN).hom (source_cartesian hN))

theorem pointComparison_first :
    (pointComparison s h F).toFunctor ⋙ (Descent.first s.forget (geometricPoint s h F)).toFunctor =
      (Descent.fromObject (realize (h.poisson F) s.pair (pair F hN))).toFunctor :=
  (squares (h.poisson F) s.pair h.base s.cubic (point_square F hN)).object_first
    (discrete_arrows h.base)

theorem pointComparison_second :
    Nonempty ((pointComparison s h F).comp (Descent.second s.forget (geometricPoint s h F)) ≅
      liftedAssociatedMap (realize (h.poisson F) h.base (schemeToPoint (Poisson F)).hom).objectsMap) :=
  (squares (h.poisson F) s.pair h.base s.cubic (point_square F hN)).second_iso
    (discrete_arrows h.base)

end Projective
end NcCubic.Paper.RelativeFibre
