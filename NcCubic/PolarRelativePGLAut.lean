/- The two group schemes over a field-valued pair represent the
automorphism sheaves of the corresponding stack objects in arbitrary
models. Their inclusion is a closed immersion of finite étale groups. -/
module
public import NcCubic.PolarRelativeIsotropyModel
public import NcCubic.PolarRelativePGLGroup
public import NcCubic.PaperRelativePGLStacks

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 325000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme RelativePGL Geometric
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Projective
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N} (s : Supports C hN)
    {K : Type} [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (x : affine K ⟶ Pairs N)
    (a : Descent.Model (quotientStack s.pair.realization))
    (c : Descent.Model (quotientStack s.cubic.realization))

abbrev pairSite := schemeSiteMap C s.pair.base hK s.pair.objects x
abbrev cubicSite := schemeSiteMap C s.cubic.base hK s.cubic.objects (x ≫ forgetPairs N)

theorem geometric_automorphisms :
    RepresentsAut (projectivePairAction hN) s.pair (pairSite s hK x) a (pairGroup hN x) ∧
    RepresentsAut (projectiveAction hN) s.cubic (cubicSite s hK x) c (cubicGroup hN x) ∧
    IsFinite (pairGroup hN x).hom ∧ Etale (pairGroup hN x).hom ∧
    IsFinite (cubicGroup hN x).hom ∧ Etale (cubicGroup hN x).hom ∧
    IsMonHom (stabilizerInclusion hN x) ∧ IsClosedImmersion (stabilizerInclusion hN x).left :=
  ⟨represents_aut (projectivePairAction hN) s.pair (pairSite s hK x) a,
    represents_aut (projectiveAction hN) s.cubic (cubicSite s hK x) c,
    geometric_stabilizers hN x⟩

end Projective
end NcCubic.Paper.RelativeFibre
