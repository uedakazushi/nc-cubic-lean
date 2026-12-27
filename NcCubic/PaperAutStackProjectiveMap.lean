/- The forgetful morphism in the projective presentation, using the
actual PGL action groupoids and their fppf quotient stacks. -/
module
public import NcCubic.PaperAutStackLarge
public import NcCubic.PaperRelativePGLFinite
public import NcCubic.PaperRelativePGLStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack.Projective

open SchemeOrbit RelativeScheme RelativePGL RelativeFibre

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN)

abbrev forgetHom := realize s.pair s.cubic (forgetProjective hN).hom

abbrev projection : s.pair.objectSite ⟶ s.cubic.objectSite :=
  Space.schemeSiteMap C s.pair.base s.pair.objects s.cubic.objects (forgetPairs N)

theorem objects_affine :
    Space.IsAffineHom C Base s.pair.base (forgetHom s).objectsMap.hom :=
  affine_yoneda (projection s) (RelativePGL.forget_affine N)

theorem objects_locallyFiniteType :
    Space.IsLocallyOfFiniteType C Base s.pair.base (forgetHom s).objectsMap.hom := by
  apply locallyFiniteType_yoneda (projection s)
  change LocallyOfFiniteType (forgetPairs N).left
  have := RelativePGL.forget_finite N
  infer_instance

theorem comparison_forget : (functorialityComparison (forgetHom s)).IsEquivalence :=
  atlas_equiv s.pair s.cubic (forgetProjective hN).hom (same_pullback (forgetProjective hN) rfl)

theorem faithful_forget : s.forget.toFunctor.Faithful :=
  quotient_faithful (forgetHom s) (realize_source s.pair s.cubic (forgetProjective hN).hom
    (same_pullback (forgetProjective hN) rfl))

theorem locallyFiniteType_on_tests :
    RelativeProperty C Base s.pair.base
      (fun _ _ f => Space.IsLocallyOfFiniteType C Base s.pair.base f.hom)
      (quotientHom (forgetHom s)) :=
  locallyFiniteType_quotient _ (comparison_forget s) (objects_locallyFiniteType s)

end NcCubic.Paper.AutStack.Projective
