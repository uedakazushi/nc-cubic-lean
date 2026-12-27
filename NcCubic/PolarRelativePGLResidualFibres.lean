/- Both 2-fibres of the relative morphism, including the Stacks
06MT residual gerbe for the point of the cubic and its 06MU
inclusion as a strictly full subcategory. -/
module
public import NcCubic.PolarRelativePGLResidualAt
public import NcCubic.PolarRelativePGLFibreData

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


structure ResidualFibres : Prop where
  fibres : FibreData s h F a c b d ha hc hb hd
  atPoint : IsResidualGerbeAt C Base s.cubic.base (c.algebraic hc)
    (modelPoint s F c) (gerbeObjects s h F c b)
  pullback : ∃ (e : b.algebraic hb ⟶ residualGerbe C Base s.cubic.base (c.algebraic hc)
      (modelPoint s F c) (gerbeObjects s h F c b) atPoint)
      (i : d.algebraic hd ⟶ a.algebraic ha) (p : d.algebraic hd ⟶ b.algebraic hb),
    e.hom.hom.toFunctor.IsEquivalence ∧
      AlgebraicSquare i (p ≫ e) (a.stackLeg c s.forget ha hc)
        (residualGerbeInclusion C Base s.cubic.base (c.algebraic hc)
          (modelPoint s F c) (gerbeObjects s h F c b) atPoint)

theorem residual_fibres : ResidualFibres s h F a c b d ha hc hb hd := by
  have hF := fibre_data s h F a c b d ha hc hb hd
  obtain ⟨i,p,hp⟩ := hF.gerbe
  exact ⟨hF,model_residual_at s h F c b hc hb,toGerbe s h F c b hc hb,
    i,p,hF.identified,hp⟩

end Projective
end NcCubic.Paper.RelativeFibre
