/- On the chosen models the actual forgetful map induces the
inclusion of stabilizers. The comparison is a single isomorphism
for all automorphisms on a given test object. -/
module
public import NcCubic.PolarRelativeIsotropyCompat
public import NcCubic.PolarRelativePGLAut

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
    (x : affine K ⟶ Pairs N)
    (a : Descent.Model (quotientStack s.pair.realization))
    (c : Descent.Model (quotientStack s.cubic.realization))

abbrev StabilizerCompatibility : Prop :=
  Compatible s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c

theorem stabilizer_compatibility : StabilizerCompatibility s hK x a c :=
  compatible s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c rfl

end Projective
end NcCubic.Paper.RelativeFibre
