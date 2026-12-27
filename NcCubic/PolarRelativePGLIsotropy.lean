/- The geometric stabilizer statement on arbitrary models of both
quotient stacks, including the action of the forgetful morphism. -/
module
public import NcCubic.PolarRelativePGLActual

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme RelativePGL Geometric
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Projective
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N} (s : Supports C hN)
    (a : Descent.Model (quotientStack s.pair.realization))
    (c : Descent.Model (quotientStack s.cubic.realization))

structure IsotropyData : Prop where
  represented : ∀ (K : Type) [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (x : affine K ⟶ Pairs N),
    RepresentsAut (projectivePairAction hN) s.pair (pairSite s hK x) a (pairGroup hN x) ∧
    RepresentsAut (projectiveAction hN) s.cubic (cubicSite s hK x) c (cubicGroup hN x) ∧
    StabilizerCompatibility s hK x a c
  geometric : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (hK : C.Contains (affine K).left), GeometricAut s hK a c

theorem isotropy_data : IsotropyData s a c := by
  constructor
  · intro K _ _ hK x
    obtain ⟨hp,hc,-⟩ := geometric_automorphisms s hK x a c
    exact ⟨hp,hc,stabilizer_compatibility s hK x a c⟩
  · intro K _ _ _ hK
    exact geometric_aut s hK a c

end Projective
end NcCubic.Paper.RelativeFibre
