/- At a specified complex point, the group schemes computed on
the projective atlas represent the automorphism sheaves on the
quotient stacks. The base point is the same as in the fibre square. -/
module
public import NcCubic.PolarRelativePointGroup
public import NcCubic.PolarRelativePointClosed
public import NcCubic.PolarRelativePGLCanonical
public import NcCubic.PolarRelativePGLFieldObject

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

abbrev pairPoint : h.base.objectSite ⟶ s.pair.objectSite :=
  schemeSiteMap C s.pair.base h.base.objects s.pair.objects (specifiedPair F hN x)

abbrev specifiedCubicSite : h.base.objectSite ⟶ s.cubic.objectSite :=
  targetPoint s.pair s.cubic (forgetProjective hN) (pairPoint s h F x)

theorem specifiedCubicSite_eq : specifiedCubicSite s h F x = sitePoint s h F :=
  (Space.siteToOver C s.pair.base).map_injective (specifiedPair_forget F hN x)

abbrev pairObject :=
  inModel (projectivePairAction hN) s.pair (pairPoint s h F x) a

abbrev cubicObject :=
  inModel (projectiveAction hN) s.cubic (specifiedCubicSite s h F x) c

theorem cubicObject_eq : cubicObject s h F x c = fieldObject s h F c := by
  unfold cubicObject
  rw [specifiedCubicSite_eq]

theorem complex_aut :
    RepresentsAut (projectivePairAction hN) s.pair (pairPoint s h F x) a (pairAt F hN x) ∧
    RepresentsAut (projectiveAction hN) s.cubic (specifiedCubicSite s h F x) c (cubicAt F hN x) :=
  ⟨represents_aut (projectivePairAction hN) s.pair (pairPoint s h F x) a,
    represents_aut (projectiveAction hN) s.cubic (specifiedCubicSite s h F x) c⟩

end Projective
end NcCubic.Paper.RelativeFibre
