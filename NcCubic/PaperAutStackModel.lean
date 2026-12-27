/- Comparison of the chart square and the relative tests under arbitrary
equivalences between algebraic-stack models and the original quotients. -/
module
public import NcCubic.PaperAutStackDescent
public import NcCubic.PolarRelativeModelMap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack
open RelativeFibre

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u w

/-- Postcomposition of a vertical isomorphism by a based functor. -/
def postcomposeIso {T : Type*} [Category* T]
    {X : BasedCategory T} {Y : BasedCategory T} {Z : BasedCategory T}
    {a b : X ⥤ᵇ Y} (e : a ≅ b) (p : Y ⥤ᵇ Z) :
    BasedFunctor.comp a p ≅ BasedFunctor.comp b p :=
  BasedNatIso.mkNatIso
    (Functor.isoWhiskerRight ((BasedNatTrans.forgetful X Y).mapIso e) p.toFunctor)
    (fun x => BasedFunctor.preserves_isHomLift p _ (e.hom.app x))

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS} {G H : GroupoidInAlgebraicSpaces C S hS B}
  (φ : GroupoidInAlgebraicSpaces.Hom G H)
  {X Y : AlgebraicStacks.{u,w} C S hS}
  (a : BasedCategory.Equivalence X.val.val (quotientStack G))
  (b : BasedCategory.Equivalence Y.val.val (quotientStack H))

/-- Object-space chart transported to the algebraic model. -/
abbrev chartVia (G : GroupoidInAlgebraicSpaces C S hS B)
    (a : BasedCategory.Equivalence X.val.val (quotientStack G)) :
    fibredCategory C S hS G.objects.obj ⟶ X.val :=
  Bicategory.InducedBicategory.mkHom ((quotientStackProjection G).comp a.inverse)

/-- The atlas square of the quotient map still commutes up to a
vertical isomorphism after identifying both quotients with small models. -/
def projectionCell :
    (associatedMap C S hS φ.objectsMap.hom).1 ≫ chartVia H b ≅
      chartVia G a ≫ (onModels φ a b).hom := by
  let α : BasedFunctor.comp (quotientStackProjection G) (quotientStackMap φ) ≅
      BasedFunctor.comp (objectSpaceMap φ) (quotientStackProjection H) :=
    BasedNatIso.mkNatIso (functorialityProjectionCellUnlifted φ)
      (functorialityProjectionCellUnlifted_isHomLift φ)
  let β : (chartVia G a).hom.comp a.functor ≅ quotientStackProjection G := by
    refine BasedNatIso.mkNatIso (Functor.isoWhiskerLeft (quotientStackProjection G).toFunctor
      ((BasedNatTrans.forgetful _ _).mapIso a.counitIso)) ?_
    intro x
    have h := a.counitIso.hom.isHomLift' ((quotientStackProjection G).obj x)
    rw [(quotientStackProjection G).w_obj] at h
    exact h
  exact Bicategory.InducedBicategory.isoMk
    (postcomposeIso (postcomposeIso β (quotientStackMap φ) ≪≫ α) b.inverse).symm

/-- Any relative condition checked on all scheme-valued base changes
of the original morphism holds on the induced morphism of the models. -/
theorem tests_onModels (P : MorphismProperty (AlgebraicSpaces C S hS))
    (ht : RelativeProperty C S hS P (quotientHom φ)) :
    RelativeProperty C S hS P (onModels φ a b).hom := by
  have : a.functor.toFunctor.IsEquivalence := a.equiv.isEquivalence_functor
  have : b.functor.toFunctor.IsEquivalence := b.equiv.isEquivalence_functor
  exact relativeProperty_of_equivalences C S hS P
    (onModels φ a b).hom.hom (quotientHom φ).hom a.functor b.functor
    (modelsSquare φ a b) ht

/-- Representability of the small morphism suffices for representability
of the actual morphism between stackifications. -/
theorem representable_of_onModels
    (hr : Stack.IsRepresentableByAlgebraicSpaces C S hS (onModels φ a b).hom.hom) :
    Stack.IsRepresentableByAlgebraicSpaces C S hS (quotientStackMap φ) := by
  have : a.functor.toFunctor.IsEquivalence := a.equiv.isEquivalence_functor
  have : b.functor.toFunctor.IsEquivalence := b.equiv.isEquivalence_functor
  exact (isRepresentableByAlgebraicSpaces_iff_of_equivalences C S hS
    (onModels φ a b).hom.hom (quotientHom φ).hom a.functor b.functor
    (modelsSquare φ a b)).2 hr

end NcCubic.Paper.AutStack
