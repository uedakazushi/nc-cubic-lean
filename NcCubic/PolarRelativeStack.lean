/- Fibre clauses of the relative moduli theorem, on a common big
fppf site for all equations. Both products are weak 2-products over
the site. The image clause distinguishes the residual gerbe from the
specified geometric point. -/
module
public import NcCubic.PolarRelativeProjections
public import NcCubic.PolarRelativeResidual

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family

variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

structure Fibres : Prop where
  point : Nonempty (CategoryTheory.Functor.IsEquivalenceOver
    (liftedFibredCategory (h.poisson F).realization.objects).p
    (h.overPoint F).p (h.pointComparison F).toFunctor)
  full : (h.residualMap F).toFunctor.Full
  faithful : (h.residualMap F).toFunctor.Faithful
  image (z : (quotientStack h.cubic.realization).obj) :
    Descent.Image (h.residualMap F) ((quotientStack h.cubic.realization).p.obj z) z ↔
      Descent.LocalImage (BigFppfOver.topology C Base h.cubic.base) (h.geometricPoint F)
        ((quotientStack h.cubic.realization).p.obj z) z
  gerbe : ∃ e : quotientStack (h.fixed F).realization ⥤ᵇ h.overGerbe F,
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver
      (quotientStack (h.fixed F).realization).p (h.overGerbe F).p e.toFunctor)

theorem fibres : h.Fibres F :=
  ⟨h.point_fibre F,(h.residual_full F).1,(h.residual_full F).2,h.residual_image F,h.gerbe_fibre F⟩

end Sites
end NcCubic.Paper.RelativeFibre
