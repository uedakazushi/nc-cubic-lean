/- The group homomorphism induced by the forgetful morphism
identifies with the inclusion of the stabilizer of the tensor. -/
module
public import NcCubic.PolarRelativePointSite
public import NcCubic.PolarRelativePointImage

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

abbrev complexTest : Over Base := sliceObject (projectivePairAction hN) s.pair V

abbrev imageObj (p : a.small.p.Fiber h.base.objectSite) :=
  (fiberFunctorOfCompEq (a.leg c s.forget).w h.base.objectSite).obj p

def onForgetting (p : a.small.p.Fiber h.base.objectSite) :
    CategoryTheory.Aut (pullbackFiber a.small.p p V.hom) →*
      CategoryTheory.Aut (pullbackFiber c.small.p (imageObj s h a c p) V.hom) :=
  onAutomorphisms (fromForget s.pair s.cubic (forgetProjective hN) a c) p V

def pairInterpretation : (complexTest s h V ⟶ pairAt F hN x) ≃*
    CategoryTheory.Aut (pullbackFiber a.small.p p V.hom) :=
  actualMul s.pair (pairPoint s h F x) V a i

def cubicInterpretation : (complexTest s h V ⟶ cubicAt F hN x) ≃*
    CategoryTheory.Aut (pullbackFiber c.small.p (imageObj s h a c p) V.hom) :=
  actualMul s.cubic (specifiedCubicSite s h F x) V c
    (imageIsoOf s.pair s.cubic (forgetProjective hN) (pairPoint s h F x) a c i)

theorem onForgetting_value (z : complexTest s h V ⟶ pairAt F hN x) :
    onForgetting s h a c V p (pairInterpretation s h F x a i V z) =
      cubicInterpretation s h F x a c i V (z ≫ forgetAt F hN x) := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact canonical_map s.pair s.cubic (forgetProjective hN) (pairPoint s h F x) V a c i rfl z

end Projective
end NcCubic.Paper.RelativeFibre
