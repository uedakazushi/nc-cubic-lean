/- The group object representing PGL in conjugation coordinates
on arbitrary complex schemes. -/
module
public import NcCubic.PaperRelativeSchemeSections
public import NcCubic.PaperRelativePGLFunctor
public import NcCubic.PaperRelativeSchemeGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory Opposite SchemeOrbit RelativeScheme
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

def object (N : ℕ) : Over Base := affine (RingOf N)

variable (N : ℕ) [NeZero N]

def groupFunctor : (Over Base)ᵒᵖ ⥤ GrpCat where
  obj X := GrpCat.of (Point N (Global X.unop))
  map f := GrpCat.ofHom (Point.map N (pull f.unop))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

def represented : (groupFunctor N ⋙ CategoryTheory.forget GrpCat).RepresentableBy (object N) where
  homEquiv {X} := (hom (RingOf N) X).trans (points N (Global X))
  homEquiv_comp {X Y} f g := by
    change points N _ (hom (RingOf N) X (f ≫ g)) =
      Point.base (pull f) (points N _ (hom (RingOf N) Y g))
    erw [RelativeScheme.hom_comp (A := RingOf N) f g]
    rfl

instance : GrpObj (object N) :=
  GrpObj.ofRepresentableBy (object N) (groupFunctor N) (represented N)

def value (X : Over Base) : (X ⟶ object N) ≃* Point N (Global X) where
  toEquiv := (represented N).homEquiv
  map_mul' :=
    ((yonedaGrpObjIsoOfRepresentableBy (object N) (groupFunctor N)
      (represented N)).hom.app (op X)).hom.map_mul

theorem value_comp {X Y : Over Base} (f : X ⟶ Y) (g : Y ⟶ object N) :
    value N X (f ≫ g) = Point.base (pull f) (value N Y g) :=
  (represented N).homEquiv_comp f g


def project : RelativeGroup.object N ⟶ object N :=
  (value N _).symm (projection N _ (RelativeGroup.value N _ (𝟙 _)))

theorem project_comp {X : Over Base} (x : X ⟶ RelativeGroup.object N) :
    value N X (x ≫ project N) = projection N _ (RelativeGroup.value N X x) := by
  rw [project,value_comp,MulEquiv.apply_symm_apply,← projection_base,← RelativeGroup.value_comp,
    Category.comp_id]

end NcCubic.Paper.RelativePGL
