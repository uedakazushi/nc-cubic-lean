/- Moving between coordinates on an affine test scheme and its
canonical ring of global sections. -/
module
public import NcCubic.PaperAutGroupIso

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory RelativeScheme
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ D]

def affineValues (A : Type) [CommRing A] [Algebra ℂ A] :
    (D →ₐ[ℂ] Global (affine A)) ≃ (D →ₐ[ℂ] A) :=
  AlgEquiv.arrowCongr (AlgEquiv.refl : D ≃ₐ[ℂ] D) (coord A).symm

theorem affineValues_apply (x : D →ₐ[ℂ] Global (affine A)) :
    affineValues A x = (coord A).symm.toAlgHom.comp x := rfl

theorem affineValues_comp (e : A →ₐ[ℂ] B) (x : D →ₐ[ℂ] Global (affine A)) :
    affineValues B ((pull (affineMap e)).comp x) = e.comp (affineValues A x) := by
  apply AlgHom.ext
  intro d
  change (coord B).symm (pull (affineMap e) (x d)) = e ((coord A).symm (x d))
  apply (coord B).injective
  rw [AlgEquiv.apply_symm_apply,← pull_coord,AlgEquiv.apply_symm_apply]

def affineHom (A D : Type) [CommRing A] [CommRing D] [Algebra ℂ A] [Algebra ℂ D] :
    (affine A ⟶ affine D) ≃ (D →ₐ[ℂ] A) :=
  (hom _ _).trans (affineValues A)

theorem affineHom_affineMap (e : D →ₐ[ℂ] A) :
    affineHom A D (affineMap e) = e := by
  have he := hom_post (𝟙 (affine A)) e
  rw [Category.id_comp] at he
  rw [affineHom,Equiv.trans_apply,he]
  exact AlgHom.ext fun d => (coord A).symm_apply_apply (e d)

variable {G : Type} [Finite G]

def affineLabels (A : Type) [CommRing A] [Algebra ℂ A] :
    (affine A ⟶ SchemeOrbit.Constant G) ≃ ((G → ℂ) →ₐ[ℂ] A) :=
  (labels (affine A)).trans (affineValues A)

theorem affineLabels_comp (e : A →ₐ[ℂ] B) (p : affine A ⟶ SchemeOrbit.Constant G) :
    affineLabels B (affineMap e ≫ p) = e.comp (affineLabels A p) := by
  rw [affineLabels,affineLabels,Equiv.trans_apply,Equiv.trans_apply,labels_comp,affineValues_comp]

theorem affineLabels_const (A : Type) [CommRing A] [Algebra ℂ A] (g : G) :
    affineLabels A (sectionOf (affine A) g) = Constant.evaluation A g := by
  rw [affineLabels,Equiv.trans_apply,labels_sectionOf]
  exact AlgHom.ext fun a => (coord A).symm.commutes (a g)

end NcCubic.Paper.SchemeAut
