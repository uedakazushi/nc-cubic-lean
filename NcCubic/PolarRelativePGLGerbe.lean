/- Pullback by the residual gerbe in the projective presentation.
The substack is characterized by local isomorphism to the specified
point in the fppf topology. -/
module
public import NcCubic.PolarRelativePGLPoint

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

abbrev residualMap := stackMap (h.residual F) s.cubic (stabilizer F hN)
abbrev overGerbe := Descent.product s.forget (residualMap s h F)

theorem residual_full :
    (residualMap s h F).toFunctor.Full ∧ (residualMap s h F).toFunctor.Faithful :=
  full_stack_map (h.residual F) s.cubic (full F hN)

theorem residual_image (z : (quotientStack s.cubic.realization).obj) :
    Descent.Image (residualMap s h F) ((quotientStack s.cubic.realization).p.obj z) z ↔
      Descent.LocalImage (BigFppfOver.topology C Base s.cubic.base) (geometricPoint s h F)
        ((quotientStack s.cubic.realization).p.obj z) z :=
  Descent.iso_criterion (realize (h.residual F) s.cubic (stabilizer F hN))
    (realize h.base s.cubic (cubic F hN)) (residual_full s h F).1 (residual_full s h F).2
    (Iso.refl (h.residual F).realization.objects.obj)
    (Category.id_comp (realize h.base s.cubic (cubic F hN)).toGroupoidHom.mapObjects) z

theorem gerbe_square :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      Descent.StackSquare (realize (h.fixed F) s.pair i) (realize (h.fixed F) (h.residual F) p)
        (realize s.pair s.cubic (forgetProjective hN).hom)
        (realize (h.residual F) s.cubic (stabilizer F hN)) := by
  obtain ⟨i,p,e,hi,hp⟩ := fixed_square F hN
  exact ⟨i,p,e,hi,hp,(squares (h.fixed F) s.pair (h.residual F) s.cubic e).stack_square
    (realize_source s.pair s.cubic (forgetProjective hN).hom (source_cartesian hN))⟩

theorem gerbe_fibre :
    ∃ e : quotientStack (h.fixed F).realization ⥤ᵇ overGerbe s h F,
      Nonempty (CategoryTheory.Functor.IsEquivalenceOver
        (quotientStack (h.fixed F).realization).p (overGerbe s h F).p e.toFunctor) := by
  obtain ⟨_,_,_,_,_,e,he,-⟩ := gerbe_square s h F
  exact ⟨e,he⟩

end Projective
end NcCubic.Paper.RelativeFibre
