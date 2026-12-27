/- The inclusion of stabilizers computes the canonical map
morMapAt on the automorphisms of every representative of the pair.
The quantifier over representatives includes the point itself. -/
module
public import NcCubic.PolarRelativePGLIsotropy
public import NcCubic.PolarRelativeCartAction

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

structure CanonicalData : Prop extends IsotropyData s a c where
  action : ∀ (K : Type) [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (x : affine K ⟶ Pairs N)
    (p : a.small.p.Fiber (schemeSiteObject C s.pair.base (X := affine K) hK))
    (i : inModel (projectivePairAction hN) s.pair (pairSite s hK x) a ≅ p),
    Canonical s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c i

theorem canonical_data : CanonicalData s a c := by
  refine ⟨isotropy_data s a c,?_⟩
  intro K _ _ hK x p i
  exact canonical s.pair s.cubic (forgetProjective hN) (pairSite s hK x) a c i rfl

end Projective
end NcCubic.Paper.RelativeFibre
