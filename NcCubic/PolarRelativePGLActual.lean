/- The automorphism sheaves here are those of the given stack
object and its actual image under the forgetful map, on any model.
The induced homomorphism is the inclusion of the stabilizer of
the pair into the finite étale stabilizer of its cubic. -/
module
public import NcCubic.PolarRelativePGLAllAut
public import NcCubic.PolarRelativeIsotropySpecified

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
    {K : Type} [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (a : Descent.Model (quotientStack s.pair.realization))
    (c : Descent.Model (quotientStack s.cubic.realization))

local notation "T" => schemeSiteObject C s.pair.base (X := affine K) hK

def GeometricAut : Prop :=
  ∀ y : a.small.p.Fiber (T), ∃ x : affine K ⟶ Pairs N,
    IdentifiesAut s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c y ∧
    IsFinite (pairGroup hN x).hom ∧ Etale (pairGroup hN x).hom ∧
    IsFinite (cubicGroup hN x).hom ∧ Etale (cubicGroup hN x).hom ∧
    IsMonHom (stabilizerInclusion hN x) ∧ IsClosedImmersion (stabilizerInclusion hN x).left

theorem geometric_aut [IsAlgClosed K] : GeometricAut s hK a c := by
  intro y
  obtain ⟨x,⟨i⟩,⟨j⟩,_,_,_,hs⟩ := geometric_point_surjective s hK a c y
  exact ⟨x,identifies_aut s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c y rfl i j,hs⟩

end Projective
end NcCubic.Paper.RelativeFibre
