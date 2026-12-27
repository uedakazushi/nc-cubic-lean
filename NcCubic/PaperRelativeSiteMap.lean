/- Naturality of the resolution of an arrow in an algebraic model.
The endpoints may be different objects of the presentation. -/
module
public import NcCubic.PolarRelativeIsoLeg
public import NcCubic.PolarRelativeIsoPresentation
public import NcCubic.PaperRelativeArrowsModel

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {X Y : GroupoidInAlgebraicSpaces C S hS B}

open CategoryTheory.Functor

variable (φ : GroupoidInAlgebraicSpaces.Hom X Y) (T : BigFppfOver C S hS)
    {x y : Objects X T} {z w : Objects Y T}

variable (m : Model (quotientStack X)) (l : Model (quotientStack Y))

abbrev modelFunctor :=
  fiberFunctorOfCompEq (m.leg l (quotientStackMap φ)).w T

def modelIso (x : Objects X T) :
    modelObject Y l (T := T) ((evaluation φ T).obj x) ≅
      (modelFunctor φ T m l).obj (modelObject X m (T := T) x) :=
  (l.toSmall T).mapIso (comparisonIso φ T x ≪≫
    (mapped φ T).mapIso (m.fibreCounit ((pointwiseToQuotientStackFiber X T).obj x)).symm)

theorem modelIso_natural (r : x ⟶ y) :
    (present Y l T).map ((evaluation φ T).map r) ≫ (modelIso φ T m l y).hom =
      (modelIso φ T m l x).hom ≫ (modelFunctor φ T m l).map ((present X m T).map r) := by
  let p := pointwiseToQuotientStackFiber X T
  let q := pointwiseToQuotientStackFiber Y T
  change (l.toSmall T).map (q.map _) ≫ (l.toSmall T).map _ =
    (l.toSmall T).map _ ≫ (l.toSmall T).map
      ((mapped φ T).map ((m.fromSmall T).map ((m.toSmall T).map (p.map r))))
  rw [← (l.toSmall T).map_comp, ← (l.toSmall T).map_comp]
  apply congrArg (l.toSmall T).map
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc, comparison_natural, Category.assoc,
    ← (mapped φ T).map_comp, ← (mapped φ T).map_comp, Model.fibreCounit_natural]


variable (e : (evaluation φ T).obj x = z) (d : (evaluation φ T).obj y = w)

/-- Objectwise identification for the leg between the chosen models. -/
def onObject (e : (evaluation φ T).obj x = z) :
    modelObject Y l (T := T) z ≅
      (modelFunctor φ T m l).obj (modelObject X m (T := T) x) :=
  (present Y l T).mapIso (eqToIso e).symm ≪≫ modelIso φ T m l x

def onArrow (r : modelObject X m (T := T) x ⟶ modelObject X m (T := T) y) :
    modelObject Y l (T := T) z ⟶ modelObject Y l (T := T) w :=
  (onObject φ T m l e).hom ≫
    (modelFunctor φ T m l).map r ≫ (onObject φ T m l d).inv

theorem onArrow_present (r : x ⟶ y) :
    onArrow φ T m l e d ((present X m T).map r) =
      (present Y l T).map ((eqToIso e).inv ≫ (evaluation φ T).map r ≫ (eqToIso d).hom) := by
  subst z w
  simp only [onArrow,onObject,eqToIso_refl,Iso.refl_inv,Iso.refl_hom,Category.id_comp,
    Category.comp_id,Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,Functor.mapIso_inv,
    Iso.symm_hom,Iso.symm_inv]
  erw [(present Y l T).map_id, (present Y l T).map_id, Category.id_comp, Category.comp_id]
  rw [← Category.assoc,← modelIso_natural,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem section_onArrow (r : modelObject X m (T := T) x ⟶ modelObject X m (T := T) y) :
    (sectionEquiv Y l (T := T) z w (onArrow φ T m l e d r)).val =
    φ.toGroupoidHom.mapArrows.app (op T) (sectionEquiv X m (T := T) x y r).val := by
  subst z w
  obtain ⟨r,rfl⟩ := (fullyFaithful X m T).homEquiv.surjective r
  change (sectionEquiv Y l _ _ (onArrow φ T m l rfl rfl ((present X m T).map r))).val =
    φ.toGroupoidHom.mapArrows.app (op T) (sectionEquiv X m x y ((present X m T).map r)).val
  rw [onArrow_present]
  simp only [eqToIso_refl,Iso.refl_inv,Iso.refl_hom,Category.id_comp,Category.comp_id]
  have h {W : GroupoidInAlgebraicSpaces C S hS B} (p : Model (quotientStack W))
      {u v : Objects W T} (r : u ⟶ v) :
      sectionEquiv W p (T := T) u v ((present W p T).map r) =
        W.toGroupoidInFunctors.evaluationArrowEquiv (op T) u v r := by
    apply congrArg (W.toGroupoidInFunctors.evaluationArrowEquiv (op T) u v)
    exact (fullyFaithful W p T).homEquiv.symm_apply_apply r
  rw [h,h]
  exact φ.toGroupoidHom.evaluation_map_arrow (op T) r

end NcCubic.Paper.RelativeArrows.Families
