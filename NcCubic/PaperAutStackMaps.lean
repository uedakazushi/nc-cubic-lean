/- The relative forgetful morphism, in both presentations. -/
module
public import NcCubic.PaperAutStackFaithful
public import NcCubic.PaperAutStackProjectiveMap
public import NcCubic.StackQuotientFiniteModel

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack
open SchemeOrbit RelativeScheme RelativePGL StackQuotient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N]

theorem tests_of_models (hN : 0 < N) (p : Suitable C (pairPresentation hN))
    (c : Suitable C (cubicPresentation hN)) (hp : p.HasModel) (hc : c.HasModel) :
    AffineOfFiniteType C Base p.base (quotientHom (forgetHom hN p c)) :=
  affine_finite_of_models.{0,0} _ hp hc (comparison_forget hN p c) (faithful_forget hN p c)
    (objects_affine hN p c) (objects_locallyFiniteType hN p c)

namespace Projective

theorem representable_of_models {hN : 0 < N} (s : Supports C hN)
    (hp : s.pair.HasModel) (hc : s.cubic.HasModel) (hf : s.forget.toFunctor.Faithful) :
    Stack.IsRepresentableByAlgebraicSpaces C Base s.cubic.base s.forget :=
  AutStack.representable_of_models.{0,0} (forgetHom s) hp hc hf

theorem tests_of_models {hN : 0 < N} (s : Supports C hN)
    (hp : s.pair.HasModel) (hc : s.cubic.HasModel) :
    AffineOfFiniteType C Base s.pair.base (quotientHom (forgetHom s)) :=
  affine_finite_of_models.{0,0} _ hp hc (comparison_forget s) (faithful_forget s)
    (objects_affine s) (objects_locallyFiniteType s)

end Projective
end NcCubic.Paper.AutStack
