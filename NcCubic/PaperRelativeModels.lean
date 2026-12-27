/- After the scheme-level slicing theorem, it remains to give
algebraic models and to use representability of the faithful
forgetful morphism. Affineness descends independently. -/
module
public import NcCubic.StackQuotientSliceExistence
public import NcCubic.PaperRelativeStatement
public import NcCubic.PaperAutStackAffine

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory StackQuotient Family RelativePGL
open Stacks.Groupoids SchemeOrbit
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace RelativePGL.Supports
open AutStack
variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

theorem affine : Stack.IsAffineHom C Base s.cubic.base s.forgetMorphism :=
  affine_quotient (AutStack.Projective.forgetHom s)
    (AutStack.Projective.comparison_forget s) (AutStack.Projective.objects_affine s)

theorem tests_of_representable (hr : Stack.IsRepresentableByAlgebraicSpaces C Base
    s.cubic.base s.forgetMorphism.hom) :
    AffineOfFiniteType C Base s.cubic.base s.forgetMorphism :=
  ⟨hr,s.affine,AutStack.Projective.locallyFiniteType_on_tests s⟩

end RelativePGL.Supports

theorem relative_of_models (hf : FixedStatement)
    (ha : ∀ {C : BigFppfSite.{0}} {G : GroupoidScheme Base} (H : Suitable C G),
      Smooth G.source.left → H.HasModel)
    (hr : ∀ (n : ℕ), 3 ≤ n →
      ∀ {C : BigFppfSite.{0}} (s : Supports C (Nat.succ_pos (n+1))),
        s.pair.HasModel → s.cubic.HasModel →
        s.forget.toFunctor.Faithful →
        Stack.IsRepresentableByAlgebraicSpaces C Base s.cubic.base s.forgetMorphism.hom) :
    RelativeStatement := by
  apply relative_of_presentations hf ha (fun H => Slice.exists_cover H)
  intro n hn C s
  let hN := Nat.succ_pos (n+1)
  apply s.tests_of_representable
  exact hr n hn s (ha s.pair (source_smooth hN (projectivePairAction hN)))
    (ha s.cubic (source_smooth hN (projectiveAction hN))) (AutStack.Projective.faithful_forget s)

end NcCubic.Paper
