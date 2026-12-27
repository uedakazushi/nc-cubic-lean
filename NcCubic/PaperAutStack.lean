/-
Finite type over the base by a smooth scheme atlas.

Parts of the proofs below adapt the following modules of AxiomMath/Stacks
(5ed82d14634e8d9576bb844c7bd4e3da66d450e7, StacksFrontier/AlgebraicGeometry/Stacks):
ChangeOfBaseCorrespondence, RepresentableDecent, SmoothLocalMorphismCancellation,
QuasiCompactMorphismPermanence. Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

The adaptations specialize the slice comparison to the identity, take compactness
directly from the scheme, and descend the two parts of Tag 06FS together without
any hypotheses on the base.
-/
module

public import NcCubic.PaperAutStackSite
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.RelativeProperties
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothLocalityFiniteness
public import StacksFrontier.AlgebraicGeometry.Stacks.CancelTwoFibreProductAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsSurjective
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactStackInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismEveryConverse
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRepresented
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Swap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v

private theorem overSection {D : Type u} [Category.{v} D] (Y : D) :
    Over.forget (Over.mk (𝟙 Y)) ⋙ Over.iteratedSliceBackward (Over.mk (𝟙 Y)) =
      𝟭 (Over (Over.mk (𝟙 Y))) := by
  have h : Over.iteratedSliceForward (Over.mk (𝟙 Y)) ⋙ Over.map (𝟙 Y) =
      Over.forget (Over.mk (𝟙 Y)) := Over.iteratedSliceForward_comp_map _
  erw [Over.mapId_eq Y, Functor.comp_id] at h
  rw [← h]
  let f := Over.mk (𝟙 Y)
  let F := Over.iteratedSliceForward f ⋙ Over.iteratedSliceBackward f
  have obj : ∀ {V : D} (v y : V ⟶ Y) (e : v ≫ 𝟙 Y = y),
      F.obj (Over.mk (Over.homMk v e : Over.mk y ⟶ f)) =
        Over.mk (Over.homMk v e : Over.mk y ⟶ f) := by
    intro V v y e
    subst y
    rfl
  have map : ∀ {V W : D} (v y : V ⟶ Y) (e : v ≫ 𝟙 Y = y)
      (w z : W ⟶ Y) (e' : w ≫ 𝟙 Y = z)
      (φ : Over.mk (Over.homMk v e : Over.mk y ⟶ f) ⟶
        Over.mk (Over.homMk w e' : Over.mk z ⟶ f)),
      HEq (F.map φ) φ := by
    intro V W v y e w z e' φ
    subst y z
    rfl
  exact Functor.hext (fun a ↦ obj a.hom.left a.left.hom (Over.w a.hom))
    fun a b φ ↦ map a.hom.left a.left.hom (Over.w a.hom) b.hom.left b.left.hom (Over.w b.hom) φ

variable (C : BigFppfSite.{u}) (S : Scheme.{u}) (hS : C.Contains S)

private theorem scheme_map (U : BigFppfOver C S hS) :
    structureMorphism C S hS (schemeStack.{u, v} C S hS U) =
      schemeAlgebraicStackMap.{u, v} C S hS
        (Over.homMk U.hom : U ⟶ Over.mk (𝟙 (C.obj hS))) := by
  apply Bicategory.InducedBicategory.hom_ext
  apply Bicategory.InducedBicategory.hom_ext
  apply BasedCategory.BasedFunctor.ext'
  let j : U ⟶ Over.mk (𝟙 (C.obj hS)) := Over.homMk U.hom
  change (Over.map j ⋙ Over.forget (Over.mk (𝟙 (C.obj hS)))) ⋙
      Over.iteratedSliceBackward (Over.mk (𝟙 (C.obj hS))) = Over.map j
  rw [Functor.assoc, overSection, Functor.comp_id]

/-- Affine tests on the target of a morphism represented by schemes. -/
private theorem qc_yoneda {U V : BigFppfOver C S hS} (j : U ⟶ V)
    (hj : QuasiCompact ((BigFppfOver.toScheme C S hS).map j)) :
    Space.IsQuasiCompact C S hS (yoneda.map j) := by
  have hps : Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (BigFppfOver.toScheme C S hS) :=
    Space.preservesLimitsOfShape_walkingCospan_toScheme C S hS
  refine Space.isQuasiCompact_of_isQuasiCompactSpace_pullback_affine C S hS
    (isAlgebraicSpace_yoneda C S hS U) (isAlgebraicSpace_yoneda C S hS V) _ ?_
  intro T hT h
  obtain ⟨a, rfl⟩ : ∃ a : T ⟶ V, yoneda.map a = h :=
    ⟨Yoneda.fullyFaithful.preimage h, Yoneda.fullyFaithful.map_preimage _⟩
  have sq := IsPullback.of_hasPullback a j
  have := (sq.map yoneda).hasPullback
  have hq : QuasiCompact ((BigFppfOver.toScheme C S hS).map (Limits.pullback.fst a j)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (sq.map (BigFppfOver.toScheme C S hS)).flip hj
  refine Space.isQuasiCompactSpace_of_iso C S hS
    ((sq.map yoneda).isoIsPullback _ _
      (IsPullback.of_hasPullback (yoneda.map a) (yoneda.map j))) ?_
  exact Space.isQuasiCompact_yoneda_of_compact C S hS (Limits.pullback a j)
    (QuasiCompact.compactSpace_of_compactSpace
      ((BigFppfOver.toScheme C S hS).map (Limits.pullback.fst a j)))

/-- The two parts of finite type on a represented chart, with the locally finite
type condition in the existential form of Tag 06FM. -/
private theorem chart_properties (U : BigFppfOver C S hS)
    (hl : LocallyOfFiniteType (C.inclusion.map U.hom))
    (hq : QuasiCompact (C.inclusion.map U.hom)) :
    let g := structureMorphism C S hS (schemeStack.{u, v} C S hS U)
    HasPropertyOnSomeSmoothDiagram C S hS
      (fun _ _ h => Space.IsLocallyOfFiniteType C S hS h) g.hom ∧
    IsQuasiCompactMorphism C S hS g := by
  dsimp only
  rw [scheme_map]
  let V := Over.mk (𝟙 (C.obj hS))
  let j : U ⟶ V := Over.homMk U.hom
  refine ⟨?_, isQuasiCompactMorphism_schemeAlgebraicStackMap.{u, v} C S hS j
    (qc_yoneda C S hS j hq)⟩
  rw [schemeAlgebraicStackMap_hom]
  refine hasPropertyOnSomeSmoothDiagram_of_prop_representingMap C S hS
    (fun _ _ h => Space.IsLocallyOfFiniteType C S hS h)
    (yoneda.obj U) (yoneda.obj V)
    (isAlgebraicSpace_yoneda C S hS U) (isAlgebraicSpace_yoneda C S hS V)
    (PresheafOfCategories.sliceElementsEquivalenceOver U)
    (PresheafOfCategories.sliceElementsEquivalenceOver V)
    (schemeFibredCategoryMap C S hS j) ?_
  rw [representingMap_schemeFibredCategoryMap]
  exact locallyFiniteType_yoneda j hl

/-- Descent of finite type along a smooth surjective scheme atlas. The second
conclusion in Tag 06FS is checked after every quasi-compact stack base change. -/
theorem finiteType_of_atlas (𝒳 : AlgebraicStacks.{u, v} C S hS) (U : BigFppfOver C S hS)
    (a : schemeStack.{u, v} C S hS U ⟶ 𝒳)
    (hs : IsRelativelySmooth C S hS a.hom)
    (he : IsSurjective C S hS a)
    (hl : LocallyOfFiniteType (C.inclusion.map U.hom))
    (hq : QuasiCompact (C.inclusion.map U.hom)) :
    AlgebraicStacks.IsFiniteType C S hS (structureMorphism C S hS 𝒳) := by
  let f := structureMorphism C S hS 𝒳
  have h := chart_properties.{u, v} C S hS U hl hq
  rw [← comp_structureMorphism C S hS a] at h
  constructor
  · refine (hasPropertyOnEverySmoothDiagram_iff_some.{u, v} C S hS
      (fun _ _ k => Space.IsLocallyOfFiniteType C S hS k)
      (Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType C S hS)
      𝒳.property (schemeStack.{u, v} C S hS (Over.mk (𝟙 (C.obj hS)))).property f.hom).2 ?_
    obtain ⟨A, B, hA, hB, p, q, b, ⟨e⟩, hp, hpe, hqs, hb⟩ := h.1
    refine ⟨A, B, hA, hB, p ≫ a.hom, q, b,
      ⟨e ≪≫ (Bicategory.associator p a.hom f.hom).symm⟩,
      isRelativelySmooth_comp C S hS p a.hom hp hs, ?_, hqs, hb⟩
    exact isSurjectiveOnObjects_comp C S hS (fibredCategory C S hS A).val.p
      (schemeFibredCategory C S hS U).val.p 𝒳.val.val.p
      (CatFiberedInGroupoids.homFunctor p) (CatFiberedInGroupoids.homFunctor a.hom)
      (CatFiberedInGroupoids.homFunctor_comp_p a.hom) hpe
      (isSurjectiveOnObjects_of_pointsMap_surjective C S hS a he)
  · intro 𝒵 g h𝒵
    let P := twoFibreProductSquareAlgebraicStacks C S hS g f
    let Q := twoFibreProductSquareAlgebraicStacks C S hS P.snd a
    have hQ := isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks C S hS P.snd a
    have hc := isQuasiCompactStack_of_isTwoFibreProduct C S hS
      (isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks C S hS g (a ≫ f))
      (isTwoFibreProduct_cancelSndSquareAlgebraicStacks C S hS g f a (a ≫ f) (Iso.refl _))
      (h.2 𝒵 g h𝒵)
    exact isQuasiCompactStack_of_isSurjective C S hS Q.fst hc
      (isSurjective_of_isTwoFibreProduct C S hS Q.swap
        (Bicategory.isTwoFibreProduct_swap hQ) he)

/-- Relative smoothness and surjectivity in the form tested on scheme-valued
objects of the target, for applications to quotient projections. -/
theorem finiteType_of_chart (𝒳 : AlgebraicStacks.{u, v} C S hS) (U : BigFppfOver C S hS)
    (a₀ : (schemeFibredCategory C S hS U).val ⥤ᵇ 𝒳.val.val)
    (hr : Stack.IsRepresentableByAlgebraicSpaces C S hS a₀)
    (he : HasRelativeProperty.{u, u, u + 1, u} C S hS
      (Space.surjectiveMorphismProperty C S hS)
      (Bicategory.InducedBicategory.mkHom a₀ : schemeFibredCategory C S hS U ⟶ 𝒳.val) hr)
    (hs : HasRelativeProperty.{u, u, u + 1, u} C S hS
      (Space.smoothMorphismProperty C S hS)
      (Bicategory.InducedBicategory.mkHom a₀ : schemeFibredCategory C S hS U ⟶ 𝒳.val) hr)
    (hl : LocallyOfFiniteType (C.inclusion.map U.hom))
    (hq : QuasiCompact (C.inclusion.map U.hom)) :
    AlgebraicStacks.IsFiniteType C S hS (structureMorphism C S hS 𝒳) := by
  let a : schemeStack.{u, v} C S hS U ⟶ 𝒳 :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom a₀)
  exact finiteType_of_atlas C S hS 𝒳 U a ⟨hr, hs⟩
    ((pointsMap_surjective_iff_isRelativelySurjective.{u, v, u} C S hS a hr).2 he) hl hq

/-- Version for the atlas supplied by the projection of a groupoid quotient.
The source here is the category of elements of a representable presheaf. -/
theorem finiteType_of_yoneda (𝒳 : AlgebraicStacks.{u, v} C S hS) (U : BigFppfOver C S hS)
    (p : fibredCategory C S hS (yoneda.obj U) ⟶ 𝒳.val)
    (hs : IsRelativelySmooth C S hS p)
    (he : IsSurjectiveOnObjects C S hS
      (fibredCategory C S hS (yoneda.obj U)).val.p 𝒳.val.val.p p.hom.toFunctor)
    (hl : LocallyOfFiniteType (C.inclusion.map U.hom))
    (hq : QuasiCompact (C.inclusion.map U.hom)) :
    AlgebraicStacks.IsFiniteType C S hS (structureMorphism C S hS 𝒳) := by
  let 𝒴 : AlgebraicStacks.{u, v} C S hS :=
    ⟨fibredCategory C S hS (yoneda.obj U),
      isAlgebraicStack_fibredCategory C S hS _ (isAlgebraicSpace_yoneda C S hS U)⟩
  let E := schemeFibredCategoryEquivalence C S hS U
  let e : schemeStack.{u, v} C S hS U ⟶ 𝒴 :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom E.functor)
  let a : 𝒴 ⟶ 𝒳 := Bicategory.InducedBicategory.mkHom p
  have heq : E.functor.toFunctor.IsEquivalence := E.equiv.isEquivalence_functor
  refine finiteType_of_atlas C S hS 𝒳 U (e ≫ a) ?_ ?_ hl hq
  · have hid : (BasedFunctor.id 𝒳.val.val).toFunctor.IsEquivalence :=
      inferInstanceAs (Functor.IsEquivalence (𝟭 _))
    exact isRelativelySmooth_of_equivalences C S hS (e.hom ≫ p) p E.functor
      (BasedFunctor.id 𝒳.val.val) (Iso.refl _) hs
  · exact isSurjective_comp C S hS e a
      (pointsMap_surjective_of_essSurj C S hS _ _ E.functor)
      (pointsMap_surjective_of_isSurjectiveOnObjects C S hS a he)

end NcCubic.Paper.AutStack
