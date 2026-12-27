/- The cubic stabilizer represents relative automorphisms on
every complex test scheme. The map for a chosen pair is injective,
and the induced map on sections agrees with forgetting its tensor. -/
module
public import NcCubic.PolarRelativePointPush

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] autGrp ptGrp

namespace Projective
open Geometric
open ProjectiveAut (Poisson)
variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 0 < n+1)
    (c : pt ⟶ Cubics (n+1)) (hc : c = point F hN ≫ baseMap hN) {D : Over Base}

variable (hd : 5 ≤ n+1) {E : Over Base}

def autEquiv (D : Over Base) :
    (D ⟶ atBase (projectiveAction hN) c) ≃* (SchemeAut.baseProduct F D).group :=
  (Hom.mulEquivCongrRight (isotropyIso F hN c hc) D).trans
    (SchemeAut.allAutomorphisms F hd D)

theorem autEquiv_value (z : D ⟶ atBase (projectiveAction hN) c) :
    autEquiv F hN c hc hd D z =
      SchemeAut.allAutomorphisms F hd D (z ≫ (isotropyIso F hN c hc).hom) := rfl

theorem autEquiv_natural (f : E ⟶ D) (z : D ⟶ atBase (projectiveAction hN) c) :
    (SchemeAut.baseProduct F D).restrict (SchemeAut.baseProduct F E) f (autEquiv F hN c hc hd D z) =
      autEquiv F hN c hc hd E (f ≫ z) := by
  rw [autEquiv_value,autEquiv_value,Category.assoc]
  exact SchemeAut.allAutomorphisms_natural F hd f _

variable (x : pt ⟶ Poisson F)

def forgetAut (D : Over Base) :
    (D ⟶ pairAt F hN x) →* (SchemeAut.baseProduct F D).group :=
  (SchemeAut.allAutomorphisms F hd D).toMonoidHom.comp (IsMonHom.monoidHom (pairAut F hN x) D)

theorem forgetAut_eq (z : D ⟶ pairAt F hN x) :
    forgetAut F hN hd x D z =
      autEquiv F hN _ (specifiedPair_forget F hN x) hd D (z ≫ forgetAt F hN x) :=
  congrArg (SchemeAut.allAutomorphisms F hd D)
    (Category.assoc z (forgetAt F hN x) (cubicIso F hN x).hom).symm

theorem forgetAut_injective (D : Over Base) :
    Function.Injective (forgetAut F hN hd x D) :=
  fun _ _ h => (cancel_mono (pairAut F hN x)).mp
    ((SchemeAut.allAutomorphisms F hd D).injective h)

theorem forgetAut_exact (φ : (SchemeAut.baseProduct F D).group) :
    (∃! z, forgetAut F hN hd x D z = φ) ↔
      SchemeAut.PushesOver F hd φ (toPoint D ≫ x) (toPoint D ≫ x) := by
  rw [← geometric_pair_iff F hN x hd]
  constructor
  · exact fun he => he.exists
  rintro ⟨z,hz⟩
  exact ⟨z,hz,fun w hw => forgetAut_injective F hN hd x D (hw.trans hz.symm)⟩

end Projective
end NcCubic.Paper.RelativeFibre
