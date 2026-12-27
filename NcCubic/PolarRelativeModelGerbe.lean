/- A model of the residual gerbe is a fully faithful substack
with exactly one point. Its atlas is reduced and Noetherian. -/
module
public import NcCubic.PolarRelativeModelPoints
public import NcCubic.PolarRelativeGerbePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family
open Descent (Model)
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)
    (b : Model (quotientStack (h.residual F).realization))
    (c : Model (quotientStack h.cubic.realization))

def modelPoint : c.points := c.pointEquiv.symm (h.cubicPoint F)

theorem model_residual_full :
    (b.leg c (h.residualMap F)).toFunctor.Full ∧
      (b.leg c (h.residualMap F)).toFunctor.Faithful :=
  b.full_faithful c _ (h.residual_full F).1 (h.residual_full F).2

theorem model_residual_range :
    Set.range (b.onPoints c (h.residualMap F)) = {h.modelPoint F c} := by
  rw [Descent.Model.range_eq]
  change c.pointEquiv.symm '' Set.range (h.residualPoints F) = _
  rw [h.residual_range,Set.image_singleton]
  rfl

theorem model_residual_subsingleton : Subsingleton b.points := by
  have := h.residual_subsingleton F
  exact b.pointEquiv.injective.subsingleton

theorem residual_atlas :
    IsReduced ((BigFppfOver.toScheme C Base h.cubic.base).obj (h.residual F).objectSite) ∧
    IsLocallyNoetherian ((BigFppfOver.toScheme C Base h.cubic.base).obj (h.residual F).objectSite) :=
  ⟨inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ))),
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))⟩

end Sites
end NcCubic.Paper.RelativeFibre
