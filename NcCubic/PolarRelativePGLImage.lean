/- Pullback along the strict full substack of the PGL quotient
given by the image of the residual gerbe. The two legs are the
inclusion of fixed pairs and their map to the gerbe. -/
module
public import NcCubic.PolarRelativeImageStack
public import NcCubic.PolarRelativePGLModels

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

abbrev strictGerbe := imageStack (b.stackLeg c (residualMap s h F) hb hc)
  (model_residual_algebraic s h F b c hb)

abbrev gerbeInclusion : strictGerbe s h F c b hc hb ⟶ c.algebraic hc :=
  Descent.inclusion (b.stackLeg c (residualMap s h F) hb hc)
    (model_residual_algebraic s h F b c hb)

abbrev toGerbe : b.algebraic hb ⟶ strictGerbe s h F c b hc hb :=
  Descent.factor (b.stackLeg c (residualMap s h F) hb hc)
    (model_residual_algebraic s h F b c hb)

theorem toGerbe_equiv : (toGerbe s h F c b hc hb).hom.hom.toFunctor.IsEquivalence :=
  Descent.factor_equiv (b.stackLeg c (residualMap s h F) hb hc)
    (model_residual_algebraic s h F b c hb)
    (model_residual_full s h F b c).1 (model_residual_full s h F b c).2

theorem gerbe_image_square :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      AlgebraicSquare (d.stackLeg a (stackMap (h.fixed F) s.pair i) hd ha)
        (d.stackLeg b (stackMap (h.fixed F) (h.residual F) p) hd hb ≫ toGerbe s h F c b hc hb)
        (a.stackLeg c s.forget ha hc) (gerbeInclusion s h F c b hc hb) := by
  obtain ⟨i,p,e,hi,hp,hs⟩ := gerbe_square s h F
  refine ⟨i,p,e,hi,hp,Descent.algebraic_square _ _ _ _ ?_⟩
  exact Descent.image_square a c b d
    (model_residual_full s h F b c).1 (model_residual_full s h F b c).2 hs

end Projective
end NcCubic.Paper.RelativeFibre
