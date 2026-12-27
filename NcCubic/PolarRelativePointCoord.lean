/- Over the distinguished base point, sections of the isotropy
group scheme are identified with the corresponding subgroup of
sections of the acting group, on arbitrary test schemes. -/
module
public import NcCubic.PolarRelativePGLPair
public import NcCubic.PolarRelativePGLGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] autGrp ptGrp

namespace Geometric
variable {G U : Over Base} [GrpObj G] (a : PointAction G U) (x : pt ⟶ U)
    {D E : Over Base}

def forgetTest (D : Over Base) : D ≅ test (T := pt) D :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ D.hom ≫ 𝟙 _ = D.hom
    rw [Category.id_comp,Category.comp_id])

abbrev atBase : Over Base := groupScheme a x

instance baseGrp : GrpObj (atBase a x) :=
  inferInstanceAs (GrpObj (groupScheme a x))

def readCoord (D : Over Base) : (D ⟶ atBase a x) →* (D ⟶ G) where
  toFun z := (forgetTest D).hom ≫ (sectionEquiv a x D z).val
  map_one' := by rw [map_one]; exact MonObj.comp_one _
  map_mul' z w := by rw [map_mul]; exact MonObj.comp_mul _ _ _

theorem read_natural (f : D ⟶ E) (z : E ⟶ atBase a x) :
    readCoord a x D (f ≫ z) = f ≫ readCoord a x E z := by
  apply Over.OverMorphism.ext
  let b := (arrow a.groupoid x).left
  let c := (fst G U).left
  change 𝟙 _ ≫ ((f ≫ z).left ≫ b) ≫ c = f.left ≫ 𝟙 _ ≫ (z.left ≫ b) ≫ c
  simp only [Category.id_comp,Over.comp_left,Category.assoc]

theorem read_inj (D : Over Base) : Function.Injective (readCoord a x D) := by
  intro z w e
  apply (sectionEquiv a x D).injective
  apply Subtype.ext
  exact (cancel_epi (forgetTest D).hom).mp e

theorem read_mem (z : D ⟶ atBase a x) :
    a.act (readCoord a x D z) (toPoint D ≫ x) = toPoint D ≫ x := by
  let r := sectionEquiv a x D z
  have h : a.act r.val (testMap (T := pt) D ≫ x) = testMap (T := pt) D ≫ x := r.property
  have ht : (forgetTest D).hom ≫ testMap (T := pt) D = toPoint D := unique _ _
  change a.act ((forgetTest D).hom ≫ r.val) _ = _
  rw [← ht,Category.assoc,← a.natural,h]

theorem read_surj (g : D ⟶ G) (hg : a.act g (toPoint D ≫ x) = toPoint D ≫ x) :
    ∃ z, readCoord a x D z = g := by
  have ht : (forgetTest D).inv ≫ toPoint D = testMap (T := pt) D := unique _ _
  have he : a.act ((forgetTest D).inv ≫ g) (testMap (T := pt) D ≫ x) = testMap (T := pt) D ≫ x := by
    rw [← ht,Category.assoc,← a.natural,hg]
  let r : fixes a x (testMap (T := pt) D) := ⟨_,he⟩
  refine ⟨(sectionEquiv a x D).symm r,?_⟩
  change (forgetTest D).hom ≫ (sectionEquiv a x D ((sectionEquiv a x D).symm r)).val = _
  rw [MulEquiv.apply_symm_apply]
  exact Iso.hom_inv_id_assoc _ _

end Geometric
end NcCubic.Paper.RelativeFibre
