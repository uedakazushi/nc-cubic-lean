/- Global complex algebras on the slice category of complex schemes. -/
module
public import NcCubic.PaperFixedCopies
public import StacksFrontier.AlgebraicGeometry.Scheme.SpecRingHomEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory Opposite SchemeOrbit
variable {X Y Z : Over Base}
variable {A B : Type} [CommRing A] [CommRing B]

def Global (X : Over Base) : Type := Scheme.Γ.obj (op X.left)

instance (X : Over Base) : CommRing (Global X) :=
  inferInstanceAs (CommRing (Scheme.Γ.obj (op X.left)))

instance (X : Over Base) : Algebra ℂ (Global X) :=
  (specRingHomEquiv ℂ X.left X.hom).toAlgebra

theorem post (f : X.left ⟶ Spec (.of A)) (p : B →+* A) :
    specRingHomEquiv B _ (f ≫ Spec.map (CommRingCat.ofHom p)) =
      (specRingHomEquiv A _ f).comp p := by
  rw [specRingHomEquiv_comp,specRingHomEquiv_specMap]
  conv_rhs => rw [← Category.comp_id f,specRingHomEquiv_comp,specRingHomEquiv_id]
  rfl

def pull (f : X ⟶ Y) : Global Y →ₐ[ℂ] Global X where
  __ := (Scheme.Γ.map f.left.op).hom
  commutes' c := by
    have h := specRingHomEquiv_comp ℂ f.left Y.hom
    rw [Over.w] at h
    exact DFunLike.congr_fun h.symm c

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) = (pull f).comp (pull g) := rfl

theorem pull_id (X : Over Base) : pull (𝟙 X) = AlgHom.id ℂ (Global X) := rfl

variable [Algebra ℂ A] [Algebra ℂ B]

abbrev affine (A : Type) [CommRing A] [Algebra ℂ A] : Over Base :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

def hom (A : Type) [CommRing A] [Algebra ℂ A] (X : Over Base) :
    (X ⟶ affine A) ≃ (A →ₐ[ℂ] Global X) where
  toFun f := {
    __ := specRingHomEquiv A X.left f.left
    commutes' c := by
      have h := post (X := X) f.left (algebraMap ℂ A)
      change specRingHomEquiv ℂ _ (f.left ≫ (affine A).hom) = _ at h
      rw [Over.w] at h
      exact DFunLike.congr_fun h.symm c }
  invFun p := Over.homMk ((specRingHomEquiv A X.left).symm p.toRingHom) (by
    apply (specRingHomEquiv ℂ X.left).injective
    rw [show (affine A).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) from rfl,
      post (X := X)]
    erw [Equiv.apply_symm_apply]
    exact RingHom.ext p.commutes)
  left_inv f := Over.OverMorphism.ext ((specRingHomEquiv A X.left).symm_apply_apply f.left)
  right_inv p := AlgHom.toRingHom_injective ((specRingHomEquiv A X.left).apply_symm_apply _)

theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ affine A) :
    hom A X (f ≫ g) = (pull f).comp (hom A Y g) :=
  AlgHom.ext fun a => DFunLike.congr_fun (specRingHomEquiv_comp A f.left g.left) a

end NcCubic.Paper.RelativeScheme
