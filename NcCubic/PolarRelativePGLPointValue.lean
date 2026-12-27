/- The specified geometric point and the residual inclusion have
the same image on classes of field-valued points. -/
module
public import NcCubic.PolarRelativeSlicePoints
public import NcCubic.PolarRelativePGLModels
public import NcCubic.PolarRelativePGLAlgebraic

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
open Descent (Model throughAtlas_value slicePoints sliceEquiv)
variable (c : Model (quotientStack s.cubic.realization))
    (hc : IsAlgebraicStack.{0,0} C Base s.cubic.base c.small)

theorem algebraicPoint_value (z : slicePoints h.base) :
    Stack.pointsMap C Base s.cubic.base _ (schemeFibredCategory C Base s.cubic.base
      h.base.objectSite).property c.src (algebraicPoint s h F c hc).hom.hom z = modelPoint s F c := by
  have w := throughAtlas_value h.base s.cubic (cubic F hN) c z
  have e : sliceEquiv h.base z = basePoint :=
    (inferInstance : Subsingleton (PrimeSpectrum ℂ)).elim _ _
  rw [e] at w
  exact w

theorem point_range :
    Set.range (Stack.pointsMap C Base s.cubic.base _ (schemeFibredCategory C Base s.cubic.base
      h.base.objectSite).property c.src (algebraicPoint s h F c hc).hom.hom) = {modelPoint s F c} := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    exact algebraicPoint_value s h F c hc z
  rintro (rfl : t = modelPoint s F c)
  exact ⟨(sliceEquiv h.base).symm basePoint,algebraicPoint_value s h F c hc _⟩

theorem point_gerbe_range (b : Model (quotientStack (h.residual F).realization)) :
    Set.range (Stack.pointsMap C Base s.cubic.base _ (schemeFibredCategory C Base s.cubic.base
      h.base.objectSite).property c.src (algebraicPoint s h F c hc).hom.hom) =
      Set.range (b.onPoints c (residualMap s h F)) :=
  (point_range s h F c hc).trans (model_residual_range s h F b c).symm

end Projective
end NcCubic.Paper.RelativeFibre
