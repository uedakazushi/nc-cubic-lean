/- On a fibre of the quotient stack, the presentation comparison
identifies the image of an arrow with that of the corresponding
arrow of the target groupoid. -/
module
public import Mathlib.CategoryTheory.Endomorphism
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.IsomorphismSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


open CategoryTheory.Functor Pseudofunctor

variable (φ : GroupoidInAlgebraicSpaces.Hom X Y) (T : BigFppfOver C S hS)
    (x : X.toGroupoidInFunctors.Evaluation (op T))

abbrev mapped := fiberFunctorOfCompEq (quotientStackMap φ).w T
abbrev evaluation := φ.toGroupoidHom.evaluation (op T)

def comparisonArrow :
    (pointwiseToQuotientStackFiber Y T).obj ((evaluation φ T).obj x) ⟶
      (mapped φ T).obj ((pointwiseToQuotientStackFiber X T).obj x) :=
  ⟨(quotientStackMap_commutes φ).hom.toNatTrans.app ⟨T,x⟩,
    (quotientStackMap_commutes φ).hom.app_isHomLift ⟨T,x⟩⟩

def comparisonIso :
    (pointwiseToQuotientStackFiber Y T).obj ((evaluation φ T).obj x) ≅
      (mapped φ T).obj ((pointwiseToQuotientStackFiber X T).obj x) := by
  have := (isFiberedInGroupoids_quotientStack Y).fiber_isGroupoid T
  exact asIso (comparisonArrow φ T x)

theorem comparison_natural {z : X.toGroupoidInFunctors.Evaluation (op T)} (r : x ⟶ z) :
    (pointwiseToQuotientStackFiber Y T).map ((evaluation φ T).map r) ≫
      (comparisonIso φ T z).hom = (comparisonIso φ T x).hom ≫
      (mapped φ T).map ((pointwiseToQuotientStackFiber X T).map r) := by
  apply Fiber.hom_ext
  have e := quotientStackMap_commutes_naturality φ
    ((CoGrothendieck.ι (evaluationGroupoidFunctor X.toGroupoidInFunctors ⋙
      Grpd.forgetToCat).toPseudofunctor' T).map r)
  rw [quotientPointwiseMap_map_ι] at e
  exact e

variable {y : Y.toGroupoidInFunctors.Evaluation (op T)} (e : (evaluation φ T).obj x = y)

def movedEnd (r : CategoryTheory.End x) : CategoryTheory.End y :=
  .of ((eqToIso e).inv ≫ (evaluation φ T).map r.asHom ≫ (eqToIso e).hom)

theorem movedEnd_arrow (r : CategoryTheory.End x) :
    (Y.toGroupoidInFunctors.evaluationArrowEquiv (op T) y y
      (movedEnd φ T x e r).asHom).val =
      φ.toGroupoidHom.mapArrows.app (op T)
        (X.toGroupoidInFunctors.evaluationArrowEquiv (op T) x x r.asHom).val := by
  subst y
  simp only [movedEnd,eqToIso_refl,Iso.refl_inv,Iso.refl_hom,Category.id_comp,Category.comp_id]
  exact φ.toGroupoidHom.evaluation_map_arrow (op T) r.asHom

def movedIso :
    (pointwiseToQuotientStackFiber Y T).obj y ≅
      (mapped φ T).obj ((pointwiseToQuotientStackFiber X T).obj x) :=
  (pointwiseToQuotientStackFiber Y T).mapIso (eqToIso e).symm ≪≫ comparisonIso φ T x

theorem moved_natural (r : CategoryTheory.End x) :
    (pointwiseToQuotientStackFiber Y T).map (movedEnd φ T x e r).asHom ≫
      (movedIso φ T x e).hom =
    (movedIso φ T x e).hom ≫ (mapped φ T).map ((pointwiseToQuotientStackFiber X T).map
      r.asHom) := by
  subst y
  simp only [movedEnd,movedIso,eqToIso_refl,Iso.refl_inv,Iso.refl_hom,Category.id_comp,
    Category.comp_id,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom,
    CategoryTheory.Functor.map_id]
  exact comparison_natural φ T x r.asHom

end NcCubic.Paper.RelativeFibre.Descent
