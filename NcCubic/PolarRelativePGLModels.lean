/- The residual gerbe in an arbitrary model of the projective
quotient, as a full substack on a reduced locally Noetherian
smooth chart and a single point. -/
module
public import NcCubic.PolarRelativePGLPoints
public import NcCubic.PolarRelativeModelResidual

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
open Descent (Model ResidualData atlas)
variable (b : Model (quotientStack (h.residual F).realization))
    (c : Model (quotientStack s.cubic.realization))

def modelPoint : c.points := c.pointEquiv.symm (cubicPoint s F)

theorem model_residual_full :
    (b.leg c (residualMap s h F)).toFunctor.Full ∧
      (b.leg c (residualMap s h F)).toFunctor.Faithful :=
  b.full_faithful c _ (residual_full s h F).1 (residual_full s h F).2

theorem model_residual_range :
    Set.range (b.onPoints c (residualMap s h F)) = {modelPoint s F c} := by
  rw [Descent.Model.range_eq]
  change c.pointEquiv.symm '' Set.range (residualPoints s h F) = _
  rw [residual_range,Set.image_singleton]
  rfl

theorem model_residual_algebraic
    (hb : IsAlgebraicStack.{0,0} C Base s.cubic.base b.small) :
    IsAlgebraicStack.{0,0} C Base s.cubic.base (Descent.imageCFG
      (b.mor c (residualMap s h F))).val :=
  (isAlgebraicStack_iff_of_equivalence C Base s.cubic.base
    (Descent.imageEquiv (b.mor c (residualMap s h F)) (model_residual_full s h F b c).1
      (model_residual_full s h F b c).2)).mp hb

theorem model_residual_data
    (hb : IsAlgebraicStack.{0,0} C Base s.cubic.base b.small) :
    ResidualData (b.mor c (residualMap s h F)) (modelPoint s F c) :=
  Descent.residual_data (b.mor c (residualMap s h F)) (modelPoint s F c)
    (model_residual_full s h F b c).1 (model_residual_full s h F b c).2
    (h.model_residual_subsingleton F b) (model_residual_range s h F b c)
    (h.residual F).objectSite (atlas (h.residual F).realization b)
    (h.residual_atlas_smooth F b hb)
    (Descent.atlas_surjective (h.residual F).realization b)
    (h.residual_atlas F).1 (h.residual_atlas F).2

end Projective
end NcCubic.Paper.RelativeFibre
