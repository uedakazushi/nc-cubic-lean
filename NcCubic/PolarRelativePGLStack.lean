/- The two 2-fibres, directly for the PGL quotient stacks.
The second morphism is a full embedding of the stabilizer gerbe
onto the class of cubic families locally isomorphic to F. -/
module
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

structure Fibres : Prop where
  point : Nonempty (CategoryTheory.Functor.IsEquivalenceOver
    (liftedFibredCategory (h.poisson F).realization.objects).p
    (overPoint s h F).p (pointComparison s h F).toFunctor)
  full : (residualMap s h F).toFunctor.Full
  faithful : (residualMap s h F).toFunctor.Faithful
  image (z : (quotientStack s.cubic.realization).obj) :
    Descent.Image (residualMap s h F) ((quotientStack s.cubic.realization).p.obj z) z ↔
      Descent.LocalImage (BigFppfOver.topology C Base s.cubic.base) (geometricPoint s h F)
        ((quotientStack s.cubic.realization).p.obj z) z
  gerbe : ∃ e : quotientStack (h.fixed F).realization ⥤ᵇ overGerbe s h F,
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (quotientStack (h.fixed F).realization).p (overGerbe s h F).p e.toFunctor)

theorem fibres : Fibres s h F :=
  ⟨point_fibre s h F,(residual_full s h F).1,(residual_full s h F).2,
    residual_image s h F,gerbe_fibre s h F⟩

end Projective
end NcCubic.Paper.RelativeFibre
