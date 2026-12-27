/- The geometric stabilizer of the pair is a finite étale closed
subgroup of that of the cubic. Arbitrary fields over ℂ are allowed. -/
module
public import NcCubic.PolarRelativePGLCanonical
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
open StackQuotient
variable {C : BigFppfSite.{0}} {hN : 0 < N} (s : Supports C hN)

/-- The automorphism sheaves on arbitrary models, with compatibility
under forgetting. Over algebraically closed fields this also quantifies
over all objects of the corresponding fibre category. -/
def Isotropy : Prop :=
  ∀ (a : AlgebraicModel s.pair) (c : AlgebraicModel s.cubic), CanonicalData s a.data c.data

theorem isotropy : s.Isotropy := fun a c => canonical_data s a.data c.data

end Supports
end NcCubic.Paper.RelativePGL
