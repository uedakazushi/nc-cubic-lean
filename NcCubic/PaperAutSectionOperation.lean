/- Extending the affine action of a group section by descent. -/
module
public import NcCubic.PaperAutAffineModel

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open SchemeOrbit (Base)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1) {T : Over Base}

def onTests (p : Sections F T) : Model.AffineOperation (over F) T where
  act {A} _ _ x t :=
    (scalarModel F A).atPoint (automorphisms F hN A (t ≫ p)) x (𝟙 _)
  natural {A B} _ _ _ _ e x t := by
    rw [Model.atPoint_comp,Category.assoc,← automorphisms_natural,scalarModel_eval,
      Category.comp_id,Category.id_comp]

theorem onTests_mul (p q : Sections F T) {A : Type} [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ over F) (t : affine A ⟶ T) :
    (onTests F hN (p*q)).act x t = (onTests F hN p).act ((onTests F hN q).act x t) t := by
  dsimp only [onTests]
  rw [MonObj.comp_mul,map_mul,Model.atPoint_mul]

def inverseTests (p : Sections F T) : Model.AffineOperation (over F) T where
  act {A} _ _ x t :=
    (scalarModel F A).atPoint ((automorphisms F hN A (t ≫ p))⁻¹ : Constant.aut F A) x (𝟙 _)
  natural {A B} _ _ _ _ e x t := by
    rw [Model.atPoint_comp,Category.assoc,← automorphisms_natural,← map_inv (Constant.extend F e),scalarModel_eval,
      Category.comp_id,Category.id_comp]

theorem cancelTests (p : Sections F T) (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ over F) (t : affine A ⟶ T) :
    (inverseTests F hN p).act ((onTests F hN p).act x t) t = x := by
  dsimp only [inverseTests,onTests]
  rw [← Model.atPoint_mul,inv_mul_cancel,Model.atPoint_one]

theorem cancelInverseTests (p : Sections F T) (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ over F) (t : affine A ⟶ T) :
    (onTests F hN p).act ((inverseTests F hN p).act x t) t = x := by
  dsimp only [inverseTests,onTests]
  rw [← Model.atPoint_mul,mul_inv_cancel,Model.atPoint_one]

variable (P : Model (over F) T)

def byTests (p : Sections F T) : P.group :=
  Model.AffineOperation.relative P (onTests F hN p) (inverseTests F hN p)
    (cancelTests F hN p) (cancelInverseTests F hN p)

theorem byTests_apply (p : Sections F T) {A : Type} [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ over F) (t : affine A ⟶ T) :
    P.atPoint (byTests F hN P p) x t = (onTests F hN p).act x t :=
  Model.AffineOperation.relative_apply P _ _ (cancelTests F hN p) (cancelInverseTests F hN p) x t

theorem byTests_mul (p q : Sections F T) :
    byTests F hN P (p*q) = byTests F hN P p * byTests F hN P q := by
  apply P.ext_affine
  intros
  rw [Model.atPoint_mul,byTests_apply,byTests_apply,byTests_apply,onTests_mul]

theorem byTests_restrict {S : Over Base} (Q : Model (over F) S) (f : S ⟶ T)
    (p : Sections F T) :
    P.restrict Q f (byTests F hN P p) = byTests F hN Q (f ≫ p) := by
  apply Q.ext_affine
  intro A _ _ x u
  rw [Model.atPoint_restrict,byTests_apply,byTests_apply]
  dsimp only [onTests]
  rw [Category.assoc]

end NcCubic.Paper.SchemeAut
