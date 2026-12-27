/- Isotropy at the named complex point and at all its decorated
lifts. The comparison with the base-changed hypersurface uses actual
automorphisms in the slice category of schemes. -/
module
public import NcCubic.PolarRelativePointExact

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
variable (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization))

structure PointInertia : Prop where
  identifies : ∀ (x : pt ⟶ Poisson F),
    cubicObject s h F x c = fieldObject s h F c ∧
    RepresentsAut (projectivePairAction hN) s.pair (pairPoint s h F x) a (pairAt F hN x) ∧
    RepresentsAut (projectiveAction hN) s.cubic (specifiedCubicSite s h F x) c (cubicAt F hN x)
  groups : ∀ (x : pt ⟶ Poisson F), IsMonHom (cubicIso F hN x).hom ∧
    IsMonHom (pairAut F hN x) ∧ IsClosedImmersion (pairAut F hN x).left ∧
    IsFinite (pairAt F hN x).hom ∧ Etale (pairAt F hN x).hom
  geometric : ∀ (hd : 5 ≤ n+1) (x : pt ⟶ Poisson F)
    (D : Over Base) (φ : (SchemeAut.baseProduct F D).group),
    (∃ z : D ⟶ pairAt F hN x, SchemeAut.allAutomorphisms F hd D (z ≫ pairAut F hN x) = φ) ↔
      SchemeAut.PushesOver F hd φ (toPoint D ≫ x) (toPoint D ≫ x)
  action : ∀ (hd : 5 ≤ n+1) (x : pt ⟶ Poisson F)
    (p : a.small.p.Fiber h.base.objectSite) (i : pairObject s h F x a ≅ p)
    (V : Over h.base.objectSite),
    Function.Injective (onForgetting s h a c V p) ∧
      ∀ z : complexTest s h V ⟶ pairAt F hN x,
        ambientAut s h F x a c i V hd
          (onForgetting s h a c V p (pairInterpretation s h F x a i V z)) =
        forgetAut F hN hd x (complexTest s h V) z
  image : ∀ (hd : 5 ≤ n+1) (x : pt ⟶ Poisson F)
    (p : a.small.p.Fiber h.base.objectSite) (i : pairObject s h F x a ≅ p)
    (V : Over h.base.objectSite) (φ : (SchemeAut.baseProduct F (complexTest s h V)).group),
    (∃! u, ambientAut s h F x a c i V hd (onForgetting s h a c V p u) = φ) ↔
      SchemeAut.PushesOver F hd φ (toPoint (complexTest s h V) ≫ x)
        (toPoint (complexTest s h V) ≫ x)

theorem point_inertia : PointInertia s h F a c where
  identifies x := ⟨cubicObject_eq s h F x c,complex_aut s h F x a c⟩
  groups x := ⟨inferInstance,inferInstance,pair_closed F hN x,pair_etale F hN x⟩
  geometric hd x _ := geometric_pair_iff F hN x hd
  action hd x _ i V :=
    ⟨onForgetting_injective s h F x a c i V hd,ambientAut_on s h F x a c i V hd⟩
  image hd x _ i V := forgetful_exact s h F x a c i V hd

end Projective
end NcCubic.Paper.RelativeFibre
