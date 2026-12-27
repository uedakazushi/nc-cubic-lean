/- The residual gerbe inside the stack of smooth cubics. Its map to
the stack of cubics is fully faithful and its image is precisely the
objects fppf-locally isomorphic to the specified equation. -/
module
public import NcCubic.PolarRelativeFibres
public import NcCubic.PolarRelativeMatching
public import NcCubic.PolarRelativeFullStack
public import NcCubic.PaperRelativeFaithful

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Family
attribute [local instance] autGrp ptGrp

variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
namespace Sites
variable (h : Sites C hN) (F : Equation (n+1) ℂ)

theorem forgetful_faithful : h.forgetful.toFunctor.Faithful :=
  RelativeScheme.quotient_faithful (realize h.pair h.cubic (RelativeScheme.forget hN).hom)
    (realize_source h.pair h.cubic (RelativeScheme.forget hN).hom
      (RelativeScheme.forget_pullback hN))

theorem residual_full :
    (h.residualMap F).toFunctor.Full ∧ (h.residualMap F).toFunctor.Faithful :=
  full_stack_map (h.residual F) h.cubic (gerbe_full F hN)

theorem residual_image (z : (quotientStack h.cubic.realization).obj) :
    Descent.Image (h.residualMap F) ((quotientStack h.cubic.realization).p.obj z) z ↔
      Descent.LocalImage (BigFppfOver.topology C Base h.cubic.base) (h.geometricPoint F)
        ((quotientStack h.cubic.realization).p.obj z) z :=
  Descent.iso_criterion (realize (h.residual F) h.cubic (gerbeToCubic F hN).hom)
    (realize h.base h.cubic (schemeToCubic F hN).hom) (h.residual_full F).1 (h.residual_full F).2
    (Iso.refl (h.residual F).realization.objects.obj)
    (Category.id_comp (realize h.base h.cubic (schemeToCubic F hN).hom).toGroupoidHom.mapObjects) z

end Sites
end NcCubic.Paper.RelativeFibre
