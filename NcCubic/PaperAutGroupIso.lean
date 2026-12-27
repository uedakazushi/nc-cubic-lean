/- Coordinates on the constant group scheme and their functoriality
on arbitrary complex test schemes. -/
module
public import NcCubic.PaperRelativeSchemeAffine
public import NcCubic.PaperAutFaithful
public import NcCubic.PaperFixedCopies

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open RelativeScheme
open SchemeOrbit (Base)
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (G : Type) [Finite G]

def constantIso : SchemeOrbit.Constant G ≅ affine (G → ℂ) :=
  Over.isoMk ((SchemeOrbit.copiesOfBase G).symm ≪≫
    asIso (sigmaSpec (fun _ : G => CommRingCat.of ℂ))) (by
      change (SchemeOrbit.copiesOfBase G).inv ≫ sigmaSpec _ ≫ Spec.map (SchemeOrbit.scalars G) = _
      rw [← SchemeOrbit.copies_structure,Iso.inv_hom_id_assoc])

variable {G} {S T : Over Base}

abbrev sectionOf (T : Over Base) (g : G) : T ⟶ SchemeOrbit.Constant G :=
  toUnit T ≫ constantGroupSchemePoint G Base g

theorem constantIso_point (g : G) :
    (constantGroupSchemePoint G Base g).left ≫ (constantIso G).hom.left =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : G => ℂ) g)) := by
  change _ ≫ (SchemeOrbit.copiesOfBase G).inv ≫ sigmaSpec _ = _
  rw [← SchemeOrbit.copies_ι _ (isColimit_constantGroupSchemeCofan G Base) g]
  change (Sigma.ι _ g ≫ (SchemeOrbit.copiesOfBase G).hom) ≫ _ = _
  rw [Category.assoc,Iso.hom_inv_id_assoc,ι_sigmaSpec]

def labels (T : Over Base) :
    (T ⟶ SchemeOrbit.Constant G) ≃ ((G → ℂ) →ₐ[ℂ] Global T) :=
  (Iso.homCongr (Iso.refl T) (constantIso G)).trans (hom (G → ℂ) T)

theorem labels_apply (p : T ⟶ SchemeOrbit.Constant G) :
    labels T p = hom _ T (p ≫ (constantIso G).hom) := by
  simp only [labels,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_inv,Category.id_comp]

theorem labels_comp (f : S ⟶ T) (p : T ⟶ SchemeOrbit.Constant G) :
    labels S (f ≫ p) = (pull f).comp (labels T p) := by
  rw [labels_apply,labels_apply,Category.assoc,RelativeScheme.hom_comp]

theorem labels_sectionOf (g : G) :
    labels T (sectionOf T g) = Constant.evaluation (Global T) g := by
  rw [labels_apply]
  apply AlgHom.ext
  intro a
  change specRingHomEquiv (G → ℂ) T.left
    (((toUnit T ≫ constantGroupSchemePoint G Base g) ≫ (constantIso G).hom).left) a =
    specRingHomEquiv ℂ T.left T.hom (a g)
  rw [Category.assoc,Over.comp_left,Over.comp_left,constantIso_point]
  exact DFunLike.congr_fun (post (X := T) T.hom (Pi.evalRingHom (fun _ : G => ℂ) g)) a

end NcCubic.Paper.SchemeAut
