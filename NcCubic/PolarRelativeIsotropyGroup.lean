/- The functor of stabilizers as a representable group functor over
the test scheme. On a field-valued point this makes the isotropy
scheme into an actual group scheme over the field. -/
module
public import NcCubic.PolarRelativeIsotropyAction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

namespace Geometric
variable {T G U : Over Base} [GrpObj G] (a : PointAction G U) (x : T ⟶ U)

def groupScheme : Over T.left := Over.mk (projection a.groupoid x).left

variable (D : Over T.left)

abbrev test : Over Base := Over.mk (D.hom ≫ T.hom)

abbrev testMap : test (T := T) D ⟶ T := Over.homMk D.hom rfl

def asSections : (D ⟶ groupScheme a x) ≃ Sections a x (testMap (T := T) D) where
  toFun z := ⟨Over.homMk z.left (by
    rw [← Over.w (projection a.groupoid x),← Category.assoc]
    change (z.left ≫ (groupScheme a x).hom) ≫ _ = _
    rw [Over.w]
    rfl),Over.OverMorphism.ext (Over.w z)⟩
  invFun z := Over.homMk z.val.left (congrArg (fun f => f.left) z.property)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext (Over.OverMorphism.ext rfl)

variable {D} {E : Over T.left}

def testArrow (f : D ⟶ E) : test (T := T) D ⟶ test (T := T) E :=
  Over.homMk f.left (by
    change f.left ≫ E.hom ≫ T.hom = D.hom ≫ T.hom
    rw [← Category.assoc,Over.w])

theorem testArrow_testMap (f : D ⟶ E) :
    testArrow (T := T) f ≫ testMap (T := T) E = testMap (T := T) D :=
  Over.OverMorphism.ext (Over.w f)

def restrictGroup (f : D ⟶ E) :
    fixes a x (testMap (T := T) E) →* fixes a x (testMap (T := T) D) where
  toFun m := ⟨testArrow (T := T) f ≫ m.val, by
    have h : a.act m.val (testMap (T := T) E ≫ x) = testMap (T := T) E ≫ x := m.property
    change a.act (testArrow (T := T) f ≫ m.val) (testMap (T := T) D ≫ x) = _
    rw [← testArrow_testMap (T := T) f,Category.assoc,← a.natural,h]⟩
  map_one' := Subtype.ext (MonObj.comp_one _)
  map_mul' _ _ := Subtype.ext (MonObj.comp_mul _ _ _)

def groupFunctor : (Over T.left)ᵒᵖ ⥤ GrpCat.{0} where
  obj Z := GrpCat.of (fixes a x (testMap (T := T) Z.unop))
  map f := GrpCat.ofHom (restrictGroup a x f.unop)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Category.id_comp _))
  map_comp f g := GrpCat.hom_ext
    (MonoidHom.ext fun m => Subtype.ext (Category.assoc
      (testArrow (T := T) g.unop) (testArrow (T := T) f.unop) m.val))

def represented :
    (groupFunctor a x ⋙ CategoryTheory.forget GrpCat).RepresentableBy (groupScheme a x) where
  homEquiv {D} := (asSections a x D).trans (equiv a x (testMap (T := T) D))
  homEquiv_comp {D E} f g := by
    apply Subtype.ext
    change ((_ ≫ arrow a.groupoid x) ≫ fst G U) =
      testArrow (T := T) f ≫ (_ ≫ arrow a.groupoid x) ≫ fst G U
    apply Over.OverMorphism.ext
    simp only [Over.comp_left,Category.assoc]
    rfl

instance : GrpObj (groupScheme a x) :=
  GrpObj.ofRepresentableBy (groupScheme a x) (groupFunctor a x) (represented a x)

def sectionEquiv (D : Over T.left) :
    (D ⟶ groupScheme a x) ≃* fixes a x (testMap (T := T) D) where
  toEquiv := (represented a x).homEquiv
  map_mul' :=
    ((yonedaGrpObjIsoOfRepresentableBy (groupScheme a x) (groupFunctor a x)
      (represented a x)).hom.app (op D)).hom.map_mul

end Geometric
end NcCubic.Paper.RelativeFibre
