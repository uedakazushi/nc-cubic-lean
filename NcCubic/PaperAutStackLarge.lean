/- Local finite type, faithfulness and the atlas comparison for the
original forgetful morphism of quotient stacks. -/
module
public import NcCubic.PaperAutStackDescent
public import NcCubic.PaperAutStackObjectMap
public import NcCubic.PolarRelativeAtlas
public import NcCubic.PaperRelativeFaithful
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothLocalityFiniteness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u

section
variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS}
  {G H : GroupoidInAlgebraicSpaces C S hS B} (φ : GroupoidInAlgebraicSpaces.Hom G H)

/-- The local finite type condition on arbitrary scheme-valued base changes. -/
theorem locallyFiniteType_quotient (h : (functorialityComparison φ).IsEquivalence)
    (hl : Space.IsLocallyOfFiniteType C S hS φ.objectsMap.hom) :
    RelativeProperty C S hS (fun _ _ f => Space.IsLocallyOfFiniteType C S hS f.hom)
      (quotientHom φ) := by
  let P : MorphismProperty (AlgebraicSpaces C S hS) :=
    fun _ _ f => Space.IsLocallyOfFiniteType C S hS f.hom
  have : P.IsStableUnderBaseChange := Space.isLocallyOfFiniteType_isStableUnderBaseChange C S hS
  have : P.IsLocalAtTarget (Space.Topology.fppf.precoverage.{u, u} C S hS) :=
    (Space.isLocallyOfFiniteType_isLocalAtTarget_fpqc.{u, u} C S hS).of_le
      (Space.fppfPrecoverage_le_fpqcPrecoverage C S hS)
  exact relative_quotient φ h P hl

end

open SchemeOrbit RelativeScheme RelativeFibre StackQuotient

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] (hN : 0 < N)
  (hP : Suitable C (pairPresentation hN)) (hU : Suitable C (cubicPresentation hN))

theorem comparison_forget : (functorialityComparison (forgetHom hN hP hU)).IsEquivalence :=
  atlas_equiv hP hU (RelativeScheme.forget hN).hom (forget_pullback hN)

theorem faithful_forget : (quotientStackMap (forgetHom hN hP hU)).toFunctor.Faithful :=
  quotient_faithful _ (realize_source hP hU (RelativeScheme.forget hN).hom (forget_pullback hN))

/-- Every algebraic space representing a scheme base change of the
forgetful map is locally of finite type over the test scheme. -/
theorem locallyFiniteType_on_tests :
    RelativeProperty C Base hP.base
      (fun _ _ f => Space.IsLocallyOfFiniteType C Base hP.base f.hom)
      (quotientHom (forgetHom hN hP hU)) :=
  locallyFiniteType_quotient _ (comparison_forget hN hP hU)
    (objects_locallyFiniteType hN hP hU)

end NcCubic.Paper.AutStack
