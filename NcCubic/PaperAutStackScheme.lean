/-
Affine base changes as schemes.

The two fibre comparisons and the construction of the terminal object adapt
StacksFrontier/AlgebraicGeometry/Stacks/TensorFunctors/AffineRightAdjoint.lean
from AxiomMath/Stacks, revision 5ed82d14634e8d9576bb844c7bd4e3da66d450e7,
licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

Here they work without a smallness hypothesis on the total categories and
are used to construct the actual slice equivalence of Stacks 02Y7.
-/
module
public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.MapDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineOverSchemeRepresentable
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFirstFactor
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
public import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceProduct
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.FibreFunctors

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w

/-- In a category fibred in groupoids a terminal object represents the
whole category over its image. -/
private theorem byTerminal {X D : Type*} [Category X] [Category D]
    (p : X ⥤ D) (hp : p.IsFiberedInGroupoids) {t : X} (ht : IsTerminal t) :
    Nonempty (StacksRepresentableCFG.EquivalenceOver p (Over.forget (p.obj t))) := by
  let K : X ⥤ Over (p.obj t) :=
    { obj := fun x => Over.mk (p.map (ht.from x))
      map := fun {x y} f => Over.homMk (p.map f) (by
        change p.map f ≫ p.map (ht.from y) = p.map (ht.from x)
        rw [← p.map_comp, ht.hom_ext (f ≫ ht.from y) (ht.from x)])
      map_id := fun x => Over.OverMorphism.ext (p.map_id x)
      map_comp := fun f g => Over.OverMorphism.ext (p.map_comp f g) }
  refine StacksRepresentableCFG.nonempty_equivalenceOver_of_isEquivalence hp
    (Functor.IsFiberedInGroupoids.over_forget _) K rfl ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y f g e
    have eq : p.map f = p.map g := congrArg CommaMorphism.left e
    have E := hp.unique_lift (ht.from y) (ht.from x) (p.map f)
      (by rw [← p.map_comp, ht.hom_ext (f ≫ ht.from y) (ht.from x)])
    exact E.unique ⟨rfl, ht.hom_ext _ _⟩ ⟨eq.symm, ht.hom_ext _ _⟩
  · intro x y f
    obtain ⟨φ, ⟨hφ, _⟩, _⟩ := hp.unique_lift (ht.from y) (ht.from x) f.left (Over.w f)
    exact ⟨φ, Over.OverMorphism.ext hφ⟩
  · intro A
    obtain ⟨x, φ, hφ⟩ := hp.exists_lift A.hom t rfl
    refine ⟨x, ⟨Over.isoMk (eqToIso (IsHomLift.domain_eq p A.hom φ)) ?_⟩⟩
    change eqToHom (IsHomLift.domain_eq p A.hom φ) ≫ A.hom = p.map (ht.from x)
    rw [ht.hom_ext (ht.from x) φ, IsHomLift.fac' p A.hom φ]
    simp

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The fibre of `yoneda.map P` over the tautological section, read on the big fppf site of `T`,
is the presheaf represented by `P` there. -/
private def fiberYonedaMapIso (T : BigFppfOver B S hS) {Y : BigFppfOver B S hS}
    (P : Y ⟶ Over.mk T.hom) :
    (smallerBasePresheafEquivalence B T.left.1 S T.left.2 hS T.hom).inverse.obj
        (Over.mk (yoneda.map P)) ≅
      yoneda.obj ((Over.iteratedSliceForward (Over.mk T.hom)).obj (Over.mk P)) := by
  refine NatIso.ofComponents (fun V => Equiv.toIso ?_) ?_
  · exact
      { toFun := fun s => Over.homMk s.1.left (congrArg CommaMorphism.left s.2)
        invFun := fun φ => ⟨Over.homMk φ.left (by
            have h := Over.w φ
            have hP := Over.w P
            change φ.left ≫ P.left = V.unop.hom at h
            change P.left ≫ T.hom = Y.hom at hP
            change φ.left ≫ Y.hom = V.unop.hom ≫ T.hom
            rw [← hP]; exact (reassoc_of% h) T.hom), Over.OverMorphism.ext (Over.w φ)⟩
        left_inv := fun s => Subtype.ext (Over.OverMorphism.ext rfl)
        right_inv := fun φ => Over.OverMorphism.ext rfl }
  · intro V V' f
    ext s
    rfl

/-- A scheme property tested on all étale charts of an algebraic space. -/
abbrev OnCharts (L : MorphismProperty Scheme.{u}) :
    MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f => Space.HoldsOnEveryEtaleChart B S hS L f.hom

private theorem etale_iso {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : X ⟶ Y) [IsIso e] :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e := by
  let E : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let : E.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine Space.presheaf_of_isIso B S hS (MorphismProperty.RespectsIso.inverseImage E _)
    (fun U => ?_) e
  change Etale ((BigFppfOver.toScheme B S hS).map (𝟙 U))
  infer_instance

/-- **An algebraic space over `T` which is affine over `T` when read over `S` is representable on
the big fppf site of `T`**, by an object whose structure morphism is an affine morphism of
schemes. -/
private theorem exists_iso_yoneda_of_isAffineHom_algebraicSpaceMap (T : BigFppfOver B S hS)
    (A : (BigFppfOver B T.left.1 T.left.2)ᵒᵖ ⥤ Type u) (hA : IsAlgebraicSpace B T.left.1 T.left.2 A)
    (haff : Space.IsAffineHom B S hS (algebraicSpaceMap B S hS T
      ((spacesOverSmallerBaseFunctor B T.left.1 S T.left.2 hS T.hom).obj ⟨A, hA⟩)).hom) :
    ∃ (Y : BigFppfOver B S hS) (P : Y ⟶ Over.mk T.hom),
      Nonempty (A ≅ yoneda.obj ((Over.iteratedSliceForward (Over.mk T.hom)).obj (Over.mk P))) ∧
        AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map P) ∧
        ∀ L : MorphismProperty Scheme.{u}, OnCharts B S hS L (algebraicSpaceMap B S hS T
          ((spacesOverSmallerBaseFunctor B T.left.1 S T.left.2 hS T.hom).obj ⟨A, hA⟩)) →
          L ((BigFppfOver.toScheme B S hS).map P) := by
  obtain ⟨Y, eY, P, hP, hPaff⟩ := Space.exists_representing_over_of_isAffineHom B S hS
    ((spacesOverSmallerBaseFunctor B T.left.1 S T.left.2 hS T.hom).obj ⟨A, hA⟩).property _ haff
  let E := smallerBasePresheafEquivalence B T.left.1 S T.left.2 hS T.hom
  let i2 : E.functor.obj A ≅ Over.mk (yoneda.map P) := Over.isoMk eY (by
    rw [← hP]; exact eY.hom_inv_id_assoc _)
  refine ⟨Y, P, ⟨E.unitIso.app A ≪≫ E.inverse.mapIso i2 ≪≫ fiberYonedaMapIso B S hS T P⟩,
    hPaff, ?_⟩
  intro L hl
  exact hl Y (Over.mk T.hom) eY.inv (𝟙 _) P (etale_iso B S hS eY.inv)
    (etale_iso B S hS _) ((Category.comp_id _).trans hP.symm)

/-- **The 2-fibre product of an affine 1-morphism of algebraic stacks with a scheme-valued point
has a terminal object, lying over an affine morphism to the point's scheme.** -/
private theorem terminalAffine
    {𝒰 𝒳 : CatFiberedInGroupoids.{u, v, u + 1, w} (BigFppfOver B S hS)}
    (g : 𝒰 ⟶ 𝒳) (hg : IsRepresentableByAlgebraicSpaces B S hS g.hom ∧
      Stack.IsAffineHom B S hS g)
    (T : BigFppfOver B S hS) (G : Over T ⥤ 𝒳.val.obj) (hG : G ⋙ 𝒳.val.p = Over.forget T) :
    ∃ Q : TwoFibreProductOver (Over.forget T) 𝒰.val.p 𝒳.val.p G g.hom.toFunctor,
      Nonempty (IsTerminal Q) ∧
        AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map Q.x.hom) ∧
        ∀ L : MorphismProperty Scheme.{u}, RelativeProperty B S hS (OnCharts B S hS L) g →
          L ((BigFppfOver.toScheme B S hS).map Q.x.hom) := by
  have hy : (Over.iteratedSliceBackward T ⋙ G) ⋙ 𝒳.val.p = Over.map T.hom := by
    rw [Functor.assoc, hG]; exact Over.iteratedSliceBackward_forget T
  obtain ⟨A, hA, ⟨e⟩⟩ := hg.1 T _ hy
  obtain ⟨Y, P, ⟨iA⟩, hPaff, hL⟩ :=
    exists_iso_yoneda_of_isAffineHom_algebraicSpaceMap B S hS T A hA (hg.2 T _ hy A hA ⟨e⟩)
  let V0 := (Over.iteratedSliceForward (Over.mk T.hom)).obj (Over.mk P)
  let e' := (e.trans (PresheafOfCategories.equivalenceOverOfIso iA)).trans
    (PresheafOfCategories.sliceElementsEquivalenceOver V0).symm
  let Q0 := e'.toEquivalence.inverse.obj (Over.mk (𝟙 V0))
  have hQ0 : IsTerminal Q0 := IsTerminal.isTerminalObj _ _ Over.mkIdTerminal
  have hx0 : Q0.x = V0 := Functor.congr_obj e'.inv.w (Over.mk (𝟙 V0))
  have hΦ := TwoFibreProductOver.isEquivalence_precomposeFst (Over.map T.hom) (Over.forget T)
    𝒰.val.p 𝒳.val.p G g.hom.toFunctor (Over.iteratedSliceBackward T) rfl
    𝒰.isFiberedInGroupoids (Functor.IsFiberedInGroupoids.over_map T.hom)
    (Functor.IsFiberedInGroupoids.over_forget T)
    (Over.iteratedSliceEquiv T).isEquivalence_inverse hG
  refine ⟨(TwoFibreProductOver.precomposeFst (Over.map T.hom) (Over.forget T)
    𝒰.val.p 𝒳.val.p G g.hom.toFunctor (Over.iteratedSliceBackward T) rfl).obj Q0,
    ⟨IsTerminal.isTerminalObj _ _ hQ0⟩, ?_⟩
  have key (L : MorphismProperty Scheme.{u}) (h : L ((BigFppfOver.toScheme B S hS).map P)) :
      ∀ (Z : Over T.left) (_ : Z = V0),
        L ((BigFppfOver.toScheme B S hS).map ((Over.iteratedSliceBackward T).obj Z).hom) := by
    rintro _ rfl
    exact h
  exact ⟨key (@AlgebraicGeometry.IsAffineHom.{u}) hPaff _ hx0,
    fun L hl => key L (hL L (hl T _ hy A hA ⟨e⟩)) _ hx0⟩

variable {𝒰 𝒳 : CatFiberedInGroupoids.{u, v, u + 1, w} (BigFppfOver B S hS)}
    (g : 𝒰 ⟶ 𝒳) (hr : IsRepresentableByAlgebraicSpaces B S hS g.hom)
    (ha : Stack.IsAffineHom B S hS g)

include hr ha

/-- The base change at a scheme-valued point is represented by an affine
morphism of schemes, with an equivalence over the entire slice category.
Every additional relative property defined by a test on all étale charts
holds for that same representing scheme morphism. -/
theorem affineSchemeWithTests
    (T : BigFppfOver B S hS) (G : Over T ⥤ 𝒳.val.obj) (hG : G ⋙ 𝒳.val.p = Over.forget T) :
    ∃ W : Over T, AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map W.hom) ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (TwoFibreProductOver.fst (Over.forget T) 𝒰.val.p 𝒳.val.p G g.hom.toFunctor)
        (Over.forget W)) ∧
      ∀ L : MorphismProperty Scheme.{u}, RelativeProperty B S hS (OnCharts B S hS L) g →
        L ((BigFppfOver.toScheme B S hS).map W.hom) := by
  obtain ⟨Q, ⟨hQ⟩, hf, hl⟩ := terminalAffine B S hS g ⟨hr, ha⟩ T G hG
  exact ⟨Q.x, hf, byTerminal _ (TwoFibreProductOver.fst_isFiberedInGroupoids
    T 𝒰.val.p 𝒳.val.p g.hom.toFunctor G 𝒰.isFiberedInGroupoids
    𝒳.isFiberedInGroupoids g.hom.w hG) hQ, hl⟩

theorem affineScheme
    (T : BigFppfOver B S hS) (G : Over T ⥤ 𝒳.val.obj) (hG : G ⋙ 𝒳.val.p = Over.forget T) :
    ∃ W : Over T, AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map W.hom) ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (TwoFibreProductOver.fst (Over.forget T) 𝒰.val.p 𝒳.val.p G g.hom.toFunctor)
        (Over.forget W)) := by
  obtain ⟨W, hf, e, _⟩ := affineSchemeWithTests B S hS g hr ha T G hG
  exact ⟨W, hf, e⟩

/-- Scheme representability in the sense of Stacks 02Y7, also on large models. -/
theorem representableScheme :
    Stacks.RepresentableMorphism.IsRepresentableMorphism 𝒰.val.p 𝒳.val.p g.hom.toFunctor := by
  intro T G hG
  obtain ⟨W, _, e⟩ := affineScheme B S hS g hr ha T G hG
  exact Stacks.RepresentableMorphism.isRepresentableCFG_of_isRepresentable _ ⟨W, e⟩

end NcCubic.Paper.AutStack
