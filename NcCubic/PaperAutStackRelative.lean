/-
Finite type for an affine morphism checked on all scheme base changes.

The affine test below adapts the argument of AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingFiniteTypeLimitImage.lean
and StacksFrontier/AlgebraicGeometry/Stacks/AffineMorphismEquivalenceQuasiCompact.lean,
revision 5ed82d14634e8d9576bb844c7bd4e3da66d450e7. Apache License, Version 2.0,
https://www.apache.org/licenses/LICENSE-2.0. We use the test on the represented
base changes directly in Tag 050T.
-/
module
public import NcCubic.PaperAutStackModel
public import NcCubic.PaperAutStackTests
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothLocalityFiniteness
public import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismEveryRelative
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringComparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v

variable (C : BigFppfSite.{u}) (S : Scheme.{u}) (hS : C.Contains S)
  {𝒳 𝒴 : AlgebraicStacks.{u, v} C S hS}

theorem qc_of_affine (f : 𝒳 ⟶ 𝒴) (hf : AlgebraicStacks.IsAffineHom C S hS f) :
    IsQuasiCompactMorphism C S hS f := by
  refine (isQuasiCompact_iff_baseChange_quasiCompact C S hS f hf.1).1 ?_
  intro U y hy F hF e
  let V := (spacesOverSmallerBaseFunctor C U.left.1 S U.left.2 hS U.hom).obj ⟨F, hF⟩
  refine Space.isQuasiCompact_of_isQuasiCompactSpace_pullback_affine C S hS
    V.property (isAlgebraicSpace_yoneda C S hS U) (algebraicSpaceMap C S hS U V).hom ?_
  intro T hT t
  obtain ⟨W, p, q, hp⟩ := hf.2 U y hy F hF e ⟨T, hT⟩ t
  exact Space.isQuasiCompactSpace_of_iso C S hS
    (hp.flip.isoIsPullback _ _ (IsPullback.of_hasPullback t _))
    (Space.isQuasiCompactSpace_yoneda_of_isAffine C S hS _ W.property)

/-- Tag 06FS from the affine and local finite type tests on schemes. The
algebraic stack presentation is arbitrary. No additional smooth atlas
data for either of the two stacks is necessary. -/
theorem finiteType_of_affine_tests (f : 𝒳 ⟶ 𝒴) (hf : AlgebraicStacks.IsAffineHom C S hS f)
    (hl : RelativeProperty C S hS
      (fun _ _ g => Space.IsLocallyOfFiniteType C S hS g.hom) f.hom) :
    AlgebraicStacks.IsFiniteType C S hS f := by
  refine ⟨?_, qc_of_affine C S hS f hf⟩
  let P : MorphismProperty ((BigFppfOver C S hS)ᵒᵖ ⥤ Type u) :=
    fun _ _ k => Space.IsLocallyOfFiniteType C S hS k
  have : (spaceProperty C S hS P).IsStableUnderBaseChange :=
    Space.isLocallyOfFiniteType_isStableUnderBaseChange C S hS
  have : (spaceProperty C S hS P).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{u, u} C S hS) :=
    (Space.isLocallyOfFiniteType_isLocalAtTarget_fpqc.{u, u} C S hS).of_le
      (Space.fppfPrecoverage_le_fpqcPrecoverage C S hS)
  exact hasPropertyOnEverySmoothDiagram_of_hasRelativeProperty.{u, u, v} C S hS P
    (Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType C S hS)
    𝒳.property 𝒴.property f.hom hf.1 hl

open RelativeFibre

/-- The model map is affine of finite type. On the original stackifications
we obtain the same statement on every scheme-valued base change. -/
theorem affine_finite_models {B : AlgebraicSpaces C S hS}
    {G H : GroupoidInAlgebraicSpaces C S hS B} (φ : GroupoidInAlgebraicSpaces.Hom G H)
    (a : BasedCategory.Equivalence 𝒳.val.val (quotientStack G))
    (b : BasedCategory.Equivalence 𝒴.val.val (quotientStack H))
    (hr : Stack.IsRepresentableByAlgebraicSpaces C S hS (onModels φ a b).hom.hom)
    (ha : Stack.IsAffineHom C S hS (quotientHom φ))
    (hl : RelativeProperty C S hS
      (fun _ _ k => Space.IsLocallyOfFiniteType C S hS k.hom) (quotientHom φ)) :
    AffineOfFiniteType C S hS (quotientHom φ) ∧
      AlgebraicStacks.IsAffineHom C S hS (onModels φ a b) ∧
      AlgebraicStacks.IsFiniteType C S hS (onModels φ a b) := by
  have hf : AlgebraicStacks.IsAffineHom C S hS (onModels φ a b) :=
    ⟨hr, tests_onModels φ a b (fun _ _ k => Space.IsAffineHom C S hS k.hom) ha⟩
  exact ⟨⟨representable_of_onModels φ a b hr, ha, hl⟩, hf,
    finiteType_of_affine_tests C S hS _ hf
      (tests_onModels φ a b (fun _ _ k => Space.IsLocallyOfFiniteType C S hS k.hom) hl)⟩

end NcCubic.Paper.AutStack
