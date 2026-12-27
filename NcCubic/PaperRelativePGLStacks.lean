/- Equivalence of presentations as a diagram of quotient stacks.
The fppf site may contain all the fixed fibres at the same time. -/
module
public import NcCubic.PaperRelativePGLStack
public import NcCubic.PaperRelativePGLSquare
public import NcCubic.PolarRelativeStackSquare
public import NcCubic.PolarRelativeSites

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme StackQuotient
open AlgebraicGeometry.Stack RelativeFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N]

structure Supports (C : BigFppfSite.{0}) (hN : 0 < N) : Prop where
  pair : Suitable C (projectivePairAction hN).groupoid
  cubic : Suitable C (projectiveAction hN).groupoid

theorem exists_common {n : ℕ} (h : 0 < n+1) (D : Set Scheme.{0}) [Small.{0} D] :
    ∃ C : BigFppfSite.{0}, Sites C h ∧ Supports C h ∧ ∀ X ∈ D, C.Contains X := by
  let G := (projectivePairAction h).groupoid
  let H := (projectiveAction h).groupoid
  obtain ⟨C,s,hc⟩ := exists_sites_aux h (insert G.objects.left (insert G.arrows.left
    (insert (pullback G.source G.target).left (insert H.objects.left (insert H.arrows.left
      (insert (pullback H.source H.target).left D))))))
  refine ⟨C,s,⟨⟨s.pair.base,hc _ ?_,hc _ ?_,hc _ ?_,s.pair.terminal⟩,
    ⟨s.pair.base,hc _ ?_,hc _ ?_,hc _ ?_,s.pair.terminal⟩⟩,fun X hx => hc X ?_⟩
  all_goals simp only [Set.mem_insert_iff]; tauto

namespace Supports
variable {hN : 0 < N} (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (v : Suitable C (cubicPresentation hN))

abbrev pairEquiv := stackMap u s.pair (pairFraming hN).comparison.hom
abbrev cubicEquiv := stackMap v s.cubic (baseFraming hN).comparison.hom
abbrev forget := stackMap s.pair s.cubic (forgetProjective hN).hom

def Comparison : Prop :=
  Nonempty (CategoryTheory.Functor.IsEquivalenceOver (quotientStack u.realization).p
    (quotientStack s.pair.realization).p (s.pairEquiv u).toFunctor) ∧
  Nonempty (CategoryTheory.Functor.IsEquivalenceOver (quotientStack v.realization).p
    (quotientStack s.cubic.realization).p (s.cubicEquiv v).toFunctor) ∧
  Descent.StackSquare (realize u s.pair (pairFraming hN).comparison.hom)
    (realize u v (RelativeScheme.forget hN).hom)
    (realize s.pair s.cubic (forgetProjective hN).hom)
    (realize v s.cubic (baseFraming hN).comparison.hom)

theorem comparison : s.Comparison u v := by
  refine ⟨(pairFraming hN).stack_equivalence u s.pair,
    (baseFraming hN).stack_equivalence v s.cubic,?_⟩
  exact (squares u s.pair v s.cubic (cartesian hN)).stack_square
    (realize_source s.pair s.cubic (forgetProjective hN).hom
      (same_pullback (forgetProjective hN) rfl))

end Supports
end NcCubic.Paper.RelativePGL
