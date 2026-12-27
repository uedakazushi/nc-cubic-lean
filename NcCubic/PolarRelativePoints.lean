/- Objects and morphisms of the pointwise quotient prestack, read as
sections of the object and arrow presheaves of the presentation. -/
module
public import NcCubic.PolarRelativePre
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

abbrev Pt (X : GroupoidInAlgebraicSpaces C S hS B) := (quotientPrestack X).obj

abbrev site {X : GroupoidInAlgebraicSpaces C S hS B} (x : Pt X) : BigFppfOver C S hS :=
  (quotientPrestack X).p.obj x

def sectionAt (x : Pt X) : X.objects.obj.obj (op (site x)) :=
  ((quotientPrestackEquivalence X).inverse.obj x).fiber

def mk (X : GroupoidInAlgebraicSpaces C S hS B) (T : BigFppfOver C S hS)
    (v : X.objects.obj.obj (op T)) : Pt X :=
  (quotientPrestackEquivalence X).functor.obj ⟨T,v⟩

theorem section_mk (T : BigFppfOver C S hS) (v : X.objects.obj.obj (op T)) :
    sectionAt (mk X T v) = v := rfl

theorem mk_section (x : Pt X) : mk X (site x) (sectionAt x) = x := rfl

def arrow {x y : Pt X} (m : x ⟶ y) : X.arrows.obj.obj (op (site x)) :=
  (X.toGroupoidInFunctors.evaluationArrowEquiv (op (site x)) _ _
    ((quotientPrestackEquivalence X).inverse.map m).fiber).val

def underlying {x y : Pt X} (m : x ⟶ y) : site x ⟶ site y :=
  (quotientPrestack X).p.map m

theorem source_arrow {x y : Pt X} (m : x ⟶ y) :
    X.source.hom.app (op (site x)) (arrow m) = sectionAt x :=
  (X.toGroupoidInFunctors.evaluationArrowEquiv (op (site x)) _ _
    ((quotientPrestackEquivalence X).inverse.map m).fiber).property.1

theorem target_arrow {x y : Pt X} (m : x ⟶ y) :
    X.target.hom.app (op (site x)) (arrow m) = X.objects.obj.map (underlying m).op (sectionAt y) :=
  (X.toGroupoidInFunctors.evaluationArrowEquiv (op (site x)) _ _
    ((quotientPrestackEquivalence X).inverse.map m).fiber).property.2

theorem morphism_ext {x y : Pt X} {m n : x ⟶ y} (hb : underlying m = underlying n)
    (ha : arrow m = arrow n) : m = n :=
  (quotientPrestackEquivalence X).inverse.map_injective
    (pointwiseHom_ext X.toGroupoidInFunctors hb ha)

theorem exists_morphism {x y : Pt X} (u : site x ⟶ site y)
    (r : X.arrows.obj.obj (op (site x))) (hs : X.source.hom.app (op (site x)) r = sectionAt x)
    (ht : X.target.hom.app (op (site x)) r = X.objects.obj.map u.op (sectionAt y)) :
    ∃ m : x ⟶ y, underlying m = u ∧ arrow m = r := by
  let m : (quotientPrestackEquivalence X).inverse.obj x ⟶
      (quotientPrestackEquivalence X).inverse.obj y :=
    ⟨u,(X.toGroupoidInFunctors.evaluationArrowEquiv _ _ _).symm ⟨r,hs,ht⟩⟩
  refine ⟨(quotientPrestackEquivalence X).functor.map m,rfl,?_⟩
  exact congrArg Subtype.val ((X.toGroupoidInFunctors.evaluationArrowEquiv _ _ _).apply_symm_apply
    ⟨r,hs,ht⟩)

theorem section_pre (f : GroupoidInAlgebraicSpaces.Hom X Y) (x : Pt X) :
    sectionAt ((pre f).obj x) = f.toGroupoidHom.mapObjects.app (op (site x)) (sectionAt x) := rfl

theorem base_pre (f : GroupoidInAlgebraicSpaces.Hom X Y) {x y : Pt X} (m : x ⟶ y) :
    underlying ((pre f).map m) = underlying m := rfl

theorem arrow_pre (f : GroupoidInAlgebraicSpaces.Hom X Y) {x y : Pt X} (m : x ⟶ y) :
    arrow ((pre f).map m) = f.toGroupoidHom.mapArrows.app (op (site x)) (arrow m) := by
  let n := (quotientPrestackEquivalence X).inverse.map m
  obtain ⟨_,hn⟩ := (quotientPointwiseMapData f).2.2 n.base.op.toLoc
  change (Y.toGroupoidInFunctors.evaluationArrowEquiv (op (site x)) _ _
    ((f.toGroupoidHom.evaluation (op (site x))).map n.fiber ≫
      ((quotientPointwiseMapData f).val.naturality n.base.op.toLoc).hom.toNatTrans.app
        (sectionAt y))).val = _
  rw [hn,eqToIso.hom,Cat.eqToHom_app]
  exact (evaluationArrow_comp_eqToHom _ _ _ _).trans
    (f.toGroupoidHom.evaluation_map_arrow _ _)

end NcCubic.Paper.RelativeFibre.Descent
