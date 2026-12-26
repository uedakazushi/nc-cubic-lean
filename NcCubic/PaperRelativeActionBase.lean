/- Equivariance of the forgetful map at the level of test algebras. -/
module
public import NcCubic.PaperRelativeActionCoordinates
public import NcCubic.PaperRelativeActionLaw

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeAction
open MvPolynomial JacobiEquations Family RelativeGroup
variable {N : ℕ} [NeZero N] {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

instance : MulAction (Point N A) (Cubic N A) where
  smul x F := ⟨cubic x.val F.val,cubic_homogeneous _ _⟩
  one_smul F := Subtype.ext ((cubic_raw 1 F.property).trans (Change.cubic_one _))
  mul_smul x y F := Subtype.ext (cubic_mul x y F.property)

theorem Cubic.val_smul (x : Point N A) (F : Cubic N A) : (x • F).val = cubic x.val F.val := rfl

theorem Cubic.base_smul (f : A →ₐ[ℂ] B) (x : Point N A) (F : Cubic N A) :
    base f (x • F) = Point.base f x • base f F :=
  Subtype.ext (cubic_base f.toRingHom _ _)

theorem Cubic.change (g : Change N A) (F : Cubic N A) :
    (Point.change g • F).val = Change.cubic g F.val := cubic_raw _ F.property

instance : MulAction (Point N A) (Couple N A) where
  smul x y := ⟨(x • y.val.1,tensor x.val y.val.2),RelativeGroup.jacobi x y.val.1.property y.property⟩
  one_smul y := Subtype.ext (Prod.ext (one_smul (Point N A) y.val.1)
    ((tensor_raw 1 _).trans (Change.tensor_one _)))
  mul_smul x z y := Subtype.ext (Prod.ext (mul_smul x z y.val.1) (tensor_mul _ _ _))

theorem Couple.smul_fst (x : Point N A) (y : Couple N A) : (x • y).val.1 = x • y.val.1 := rfl

theorem Couple.smul_snd (x : Point N A) (y : Couple N A) :
    (x • y).val.2 = tensor x.val y.val.2 := rfl

theorem Couple.base_smul (f : A →ₐ[ℂ] B) (x : Point N A) (y : Couple N A) :
    base f (x • y) = Point.base f x • base f y :=
  Subtype.ext (Prod.ext (Cubic.base_smul _ _ _) (tensor_base f.toRingHom _ _))

theorem Couple.change (g : Change N A) (y : Couple N A) :
    (Point.change g • y).val.2 = Change.tensor g y.val.2 := tensor_raw _ _

end NcCubic.Paper.RelativeAction
