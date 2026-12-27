/- On geometric points the two isotropy group schemes are finite
étale and forgetting the Poisson bracket is a closed immersion of
group schemes. No hypothesis of reducedness is needed on the scheme
parametrizing brackets. -/
module
public import NcCubic.PolarRelativePGLSubgroup
public import NcCubic.PolarRelativeIsotropyHom

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false


open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective

variable {N : ℕ} [NeZero N] (hN : 0 < N) {K : Type} [Field K] [Algebra ℂ K]

open Geometric
variable (x : affine K ⟶ Pairs N)

abbrev pairGroup := groupScheme (projectivePairAction hN) x
abbrev cubicGroup := groupScheme (projectiveAction hN) (x ≫ forgetPairs N)

def stabilizerInclusion : pairGroup hN x ⟶ cubicGroup hN x :=
  groupArrow (forgetProjective hN) x

theorem geometric_stabilizers :
    IsFinite (pairGroup hN x).hom ∧ Etale (pairGroup hN x).hom ∧
    IsFinite (cubicGroup hN x).hom ∧ Etale (cubicGroup hN x).hom ∧
    IsMonHom (stabilizerInclusion hN x) ∧ IsClosedImmersion (stabilizerInclusion hN x).left :=
  ⟨(pair_geometric hN x).1,(pair_geometric hN x).2,
    (cubic_geometric hN (x ≫ forgetPairs N)).1,(cubic_geometric hN (x ≫ forgetPairs N)).2,
    is_group_hom (forgetProjective hN) x rfl,geometric_closed hN x⟩

end Projective
end NcCubic.Paper.RelativeFibre
