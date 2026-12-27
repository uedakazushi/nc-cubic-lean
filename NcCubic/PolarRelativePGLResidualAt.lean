/- The strict full image is a residual gerbe in the sense of
Stacks 06MT. The 2-pullback along its actual inclusion (06MU)
is the fixed Poisson quotient, with both projections specified. -/
module
public import NcCubic.PolarRelativeResidualAt
public import NcCubic.PolarRelativePGLImage
public import NcCubic.PolarRelativePGLPointValue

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

abbrev gerbeObjects : ObjectProperty c.small.obj :=
  (CatFiberedInGroupoids.homFunctor (b.mor c (residualMap s h F))).essImage

include hb in
theorem model_residual_at :
    IsResidualGerbeAt C Base s.cubic.base (c.algebraic hc) (modelPoint s F c)
      (gerbeObjects s h F c b) := by
  exact Descent.residual_at (b.stackLeg c (residualMap s h F) hb hc)
    (model_residual_full s h F b c).1 (model_residual_full s h F b c).2
    (modelPoint s F c) (model_residual_data s h F b c hb)

abbrev residualInclusion :=
  residualGerbeInclusion C Base s.cubic.base (c.algebraic hc) (modelPoint s F c)
    (gerbeObjects s h F c b) (model_residual_at s h F c b hc hb)

theorem residual_square :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      AlgebraicSquare (d.stackLeg a (stackMap (h.fixed F) s.pair i) hd ha)
        (d.stackLeg b (stackMap (h.fixed F) (h.residual F) p) hd hb ≫ toGerbe s h F c b hc hb)
        (a.stackLeg c s.forget ha hc) (residualInclusion s h F c b hc hb) :=
  gerbe_image_square s h F a c b d ha hc hb hd

end Projective
end NcCubic.Paper.RelativeFibre
