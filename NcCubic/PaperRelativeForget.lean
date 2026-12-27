/- The projective forgetful morphism on the fppf stackification
and on each algebraic model. The morphisms here are the legs of
both 2-fibre products. -/
module
public import NcCubic.StackQuotientAlgebraicModel
public import NcCubic.PaperAutStackLeg
public import NcCubic.PaperAutStackProjectiveMap

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack
open StackQuotient RelativeFibre RelativeFibre.Descent SchemeOrbit Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
open AutStack
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

abbrev forgetMorphism := quotientHom (AutStack.Projective.forgetHom s)

def forgetOn (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic) :
    a.obj ⟶ c.obj :=
  a.data.stackLeg c.data s.forget a.algebraic c.algebraic

def Forgetful : Prop :=
  AffineOfFiniteType C Base s.cubic.base s.forgetMorphism ∧
    ∀ (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic),
      AlgebraicStacks.IsAffineHom C Base s.cubic.base (s.forgetOn a c) ∧
      AlgebraicStacks.IsFiniteType C Base s.cubic.base (s.forgetOn a c)

theorem forgetful_of_tests
    (hf : AffineOfFiniteType C Base s.cubic.base s.forgetMorphism) :
    s.Forgetful :=
  ⟨hf,fun a c => affine_finite_stackLeg (AutStack.Projective.forgetHom s) hf
    a.data c.data a.algebraic c.algebraic⟩

end NcCubic.Paper.RelativePGL.Supports
