/- Representing a principal open on test algebras. -/
module
public import NcCubic.PaperRelativeGroupFunctor
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def away (d : A) (B : Type) [CommRing B] [Algebra ℂ B] :
    (Localization.Away d →ₐ[ℂ] B) ≃ {f : A →ₐ[ℂ] B // IsUnit (f d)} where
  toFun f := ⟨f.comp (Algebra.algHom ℂ A _),
    (IsLocalization.Away.algebraMap_isUnit d).map f⟩
  invFun f := IsLocalization.liftAlgHom (M := Submonoid.powers d) (f := f.val) (by
    rintro ⟨_,n,rfl⟩
    change IsUnit (f.val (d^n))
    rw [map_pow]
    exact f.property.pow n)
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    ext x
    exact IsLocalization.lift_eq _ x
  right_inv f := by
    apply Subtype.ext
    ext x
    exact IsLocalization.lift_eq _ x

def yoneda (e : ∀ (D : Type) [CommRing D] [Algebra ℂ D],
    (A →ₐ[ℂ] D) ≃ (B →ₐ[ℂ] D))
    (h : ∀ (D E : Type) [CommRing D] [CommRing E] [Algebra ℂ D] [Algebra ℂ E]
      (f : A →ₐ[ℂ] D) (g : D →ₐ[ℂ] E), e E (g.comp f) = g.comp (e D f)) :
    A ≃ₐ[ℂ] B := by
  let f := (e B).symm (AlgHom.id ℂ B)
  let g := e A (AlgHom.id ℂ A)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  ·
    rw [show g = e A (AlgHom.id ℂ A) from rfl,← h,AlgHom.comp_id]
    exact (e B).apply_symm_apply _
  ·
    apply (e A).injective
    rw [h,show e B f = _ from (e B).apply_symm_apply _,AlgHom.comp_id]


end NcCubic.Paper.RelativeGroup
