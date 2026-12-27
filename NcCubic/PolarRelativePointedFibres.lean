/- The two prescribed pullbacks and the homomorphism of
isotropy groups for every Poisson structure on the named cubic. -/
module
public import NcCubic.PolarRelativePGLResidualFibres
public import NcCubic.PolarRelativePointInertia
public import NcCubic.PolarRelativePointEval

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
open Descent (Model AlgebraicSquare imageStack)
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))
    (b : Model (quotientStack (h.residual F).realization))
    (d : Model (quotientStack (h.fixed F).realization))
    (ha : IsAlgebraicStack.{0,0} C Base s.cubic.base a.small)
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)
    (hb : IsAlgebraicStack.{0,0} C Base s.cubic.base b.small)
    (hd : IsAlgebraicStack.{0,0} C Base s.cubic.base d.small)

structure PointedFibres : Prop extends ResidualFibres s h F a c b d ha hc hb hd where
  inertia : PointInertia s h F a c
  inclusion : ∀ (x : pt ⟶ Poisson F),
    (a.small.p.twoYonedaEvaluation h.base.objectSite).obj
        (chooseBracket h F x ≫ algebraicInclusion s h F a ha).hom.hom = pairObject s h F x a

theorem pointed_fibres : PointedFibres s h F a c b d ha hc hb hd :=
  ⟨residual_fibres s h F a c b d ha hc hb hd,point_inertia s h F a c,
    fun x => inclusion_object s h F x a ha⟩

end Projective
end NcCubic.Paper.RelativeFibre
