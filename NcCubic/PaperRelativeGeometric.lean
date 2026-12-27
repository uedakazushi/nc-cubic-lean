/- The geometric stabilizer of the pair is a finite étale closed
subgroup of that of the cubic. Arbitrary fields over ℂ are allowed. -/
module
public import NcCubic.PolarRelativePGLAut
public import NcCubic.StackQuotientAlgebraicModel

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory RelativeFibre RelativeFibre.Projective
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} [NeZero N] (hN : 0 < N)

def Stabilizers : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (x : RelativeScheme.affine K ⟶ Pairs N),
    IsFinite (pairGroup hN x).hom ∧ Etale (pairGroup hN x).hom ∧
    IsFinite (cubicGroup hN x).hom ∧ Etale (cubicGroup hN x).hom ∧
    IsMonHom (stabilizerInclusion hN x) ∧
    IsClosedImmersion (stabilizerInclusion hN x).left

theorem stabilizers : Stabilizers hN := by
  intro K _ _ x
  exact geometric_stabilizers hN x

namespace Supports
open StackQuotient RelativeScheme Geometric
variable {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

/-- On each test field in the site, the stabilizers represent
the actual automorphism sheaves, with their group operations. -/
def Isotropy : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (x : affine K ⟶ Pairs N) (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic),
    RepresentsAut (projectivePairAction hN) s.pair (pairSite s hK x) a.data (pairGroup hN x) ∧
    RepresentsAut (projectiveAction hN) s.cubic (cubicSite s hK x) c.data (cubicGroup hN x)

theorem isotropy : s.Isotropy := by
  intro K _ _ hK x a c
  obtain ⟨hp,hc,-⟩ := geometric_automorphisms s hK x a.data c.data
  exact ⟨hp,hc⟩

end Supports
end NcCubic.Paper.RelativePGL
