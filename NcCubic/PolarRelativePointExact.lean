/- The image of the homomorphism induced on stack automorphisms
is precisely the group preserving the bivector on the base-changed
cubic. The test scheme may be nonreduced. -/
module
public import NcCubic.PolarRelativePointInterpret

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 465000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme RelativePGL
open ProjectiveAut (Poisson)
attribute [local instance] autGrp ptGrp
namespace Projective
variable {C : BigFppfSite.{0}} {n : ℕ} {hN : 0 < n+1}
    (s : Supports C hN) (h : Sites C hN) (F : Equation (n+1) ℂ)
open Geometric Descent
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable (x : pt ⟶ Poisson F)
    (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))

open CategoryTheory.Functor
local instance {B : Type 1} [Category.{0} B] {X : BasedCategory.{1,1} B}
    (m : Model X) : m.small.p.IsFibered := m.src.isFibered

variable {p : a.small.p.Fiber h.base.objectSite} (i : pairObject s h F x a ≅ p)
    (V : Over h.base.objectSite)

variable (hd : 5 ≤ n+1)

def ambientAut :
    CategoryTheory.Aut (pullbackFiber c.small.p (imageObj s h a c p) V.hom) ≃*
      (SchemeAut.baseProduct F (complexTest s h V)).group :=
  (cubicInterpretation s h F x a c i V).symm.trans
    (autEquiv F hN _ (specifiedPair_forget F hN x) hd (complexTest s h V))

theorem ambientAut_on (z : complexTest s h V ⟶ pairAt F hN x) :
    ambientAut s h F x a c i V hd
      (onForgetting s h a c V p (pairInterpretation s h F x a i V z)) =
    forgetAut F hN hd x (complexTest s h V) z := by
  rw [onForgetting_value,ambientAut,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  exact (forgetAut_eq F hN hd x z).symm

include i hd in
theorem onForgetting_injective :
    Function.Injective (onForgetting s h a c V p) := by
  intro u v e
  obtain ⟨z,rfl⟩ := (pairInterpretation s h F x a i V).surjective u
  obtain ⟨w,rfl⟩ := (pairInterpretation s h F x a i V).surjective v
  apply congrArg (pairInterpretation s h F x a i V)
  apply forgetAut_injective F hN hd x (complexTest s h V)
  rw [← ambientAut_on s h F x a c i V hd, ← ambientAut_on s h F x a c i V hd,e]

theorem forgetful_exact (φ : (SchemeAut.baseProduct F (complexTest s h V)).group) :
    (∃! u, ambientAut s h F x a c i V hd (onForgetting s h a c V p u) = φ) ↔
      SchemeAut.PushesOver F hd φ (toPoint (complexTest s h V) ≫ x)
        (toPoint (complexTest s h V) ≫ x) := by
  exact (image_by_equiv (pairInterpretation s h F x a i V).toEquiv
    (fun u => ambientAut s h F x a c i V hd (onForgetting s h a c V p u))
    (forgetAut F hN hd x (complexTest s h V))
    (ambientAut_on s h F x a c i V hd) φ).trans
      (forgetAut_exact F hN hd x φ)

end Projective
end NcCubic.Paper.RelativeFibre
