/- Descent from affine tests. The constant group scheme represents
relative automorphisms of the actual fiber product over every complex
scheme, without a separatedness or finiteness condition on that scheme. -/
module
public import NcCubic.PaperAutSectionOperation
public import NcCubic.PaperAutModelBase

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open SchemeOrbit (Base)
open ProjectiveAut (group)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)
  {T S : Over Base} (P : Model (over F) T)

def labelRule (φ : P.group) : AffineRule T (SchemeOrbit.Constant (group F)) where
  value {A} _ _ t := (automorphisms F hN A).symm (P.restrict (scalarModel F A) t φ)
  natural {A B} _ _ _ _ e t := by
    apply (automorphisms F hN B).injective
    rw [MulEquiv.apply_symm_apply,← automorphisms_natural,MulEquiv.apply_symm_apply,
      ← scalarModel_restrict,Model.restrict_comp]

theorem restrict_bySection (A : Type) [CommRing A] [Algebra ℂ A]
    (t : affine A ⟶ T) (p : Sections F T) :
    P.restrict (scalarModel F A) t (byTests F hN P p) =
      automorphisms F hN A (t ≫ p) := by
  apply (scalarModel F A).ext_affine
  intro B _ _ x u
  rw [Model.atPoint_restrict,byTests_apply]
  dsimp only [onTests]
  let e := affineHom B A u
  have he : affineMap e = u := (affineHom B A).injective (affineHom_affineMap _)
  rw [Category.assoc,← he,← automorphisms_natural,scalarModel_eval,Category.id_comp]

theorem sections_bijective : Function.Bijective (byTests F hN P) := by
  constructor
  · intro p q he
    apply affine_ext
    intro A _ _ t
    apply (automorphisms F hN A).injective
    rw [← restrict_bySection F hN P,← restrict_bySection F hN P]
    exact congrArg (P.restrict (scalarModel F A) t) he
  · intro φ
    obtain ⟨p,hp⟩ := (labelRule F hN P φ).representable
    refine ⟨p,?_⟩
    apply P.ext_affine
    intro A _ _ x t
    have h : P.restrict (scalarModel F A) t (byTests F hN P p) =
        P.restrict (scalarModel F A) t φ := by
      rw [restrict_bySection F hN P,hp]
      exact (automorphisms F hN A).apply_symm_apply _
    have he := congrArg (fun ψ => (scalarModel F A).atPoint ψ x (𝟙 _)) h
    simpa only [Model.atPoint_restrict,Category.id_comp] using he

/-- The full relative automorphism group in any model of the pullback. -/
def modelEquiv : Sections F T ≃* P.group where
  toEquiv := Equiv.ofBijective (byTests F hN P) (sections_bijective F hN P)
  map_mul' := byTests_mul F hN P

theorem modelEquiv_natural (Q : Model (over F) S) (f : S ⟶ T) (p : Sections F T) :
    P.restrict Q f (modelEquiv F hN P p) = modelEquiv F hN Q (f ≫ p) :=
  byTests_restrict F hN P Q f p

/-- The isomorphism is natural with respect to the cartesian comparison
map between the two actual families of schemes. -/
theorem modelEquiv_square (Q : Model (over F) S) (f : S ⟶ T) (p : Sections F T) :
    (modelEquiv F hN Q (f ≫ p)).asIso.hom.left ≫ (P.transfer Q f).left =
      (P.transfer Q f).left ≫ (modelEquiv F hN P p).asIso.hom.left := by
  have h := congrArg Over.Hom.left ((P.restrict_iff Q f _ _).mp (modelEquiv_natural F hN P Q f p))
  exact h

/-- The same identification on the canonical fiber product. -/
def allAutomorphisms (T : Over Base) :
    Sections F T ≃* Aut (Over.mk (Limits.pullback.snd (projection F) T.hom)) :=
  modelEquiv F hN (Model.canonical (over F) T)

theorem allAutomorphisms_natural (f : S ⟶ T) (p : Sections F T) :
    (Model.canonical (over F) T).restrict (Model.canonical (over F) S) f
      (allAutomorphisms F hN T p) = allAutomorphisms F hN S (f ≫ p) :=
  modelEquiv_natural F hN _ _ f p

end NcCubic.Paper.SchemeAut
