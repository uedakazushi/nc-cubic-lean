/- On each standard projective chart the functor of solutions in the
twisted bundle agrees with the affine coordinate-ring construction. -/
module
public import NcCubic.PaperFamilyNormalize
public import NcCubic.PaperFamilyAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
open scoped TensorProduct
variable {N : ℕ} (d : Coeff N)
variable (A : Type) [CommRing A] [Algebra ℂ A]

def affineValues (x : OpenPoint d A) :=
  letI := x.val.toRingHom.toAlgebra
  ChartAlgebra (chartForm d) →ₐ[BaseRing d] A

def solutionsAt (F : Normalized d A) :=
  {P : Exterior N A // Jacobi F.val.form P}

def atPointEquiv (x : OpenPoint d A) :
    affineValues d A x ≃ solutionsAt d A (openEquiv d A x) :=
  letI := x.val.toRingHom.toAlgebra
  solutions (B := A) (chartForm d)

def normalizedSigma : (Σ F : Normalized d A, solutionsAt d A F) ≃ NormalizedSolutions d A where
  toFun y := ⟨⟨y.1.val,y.2.val⟩,y.1.property,y.2.property⟩
  invFun y := ⟨⟨y.val.equation,y.property.1⟩,⟨y.val.tensor,y.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def chartPoints : (Σ x : OpenPoint d A, affineValues d A x) ≃ InChart d A :=
  ((Equiv.sigmaCongr (openEquiv d A) (atPointEquiv d A)).trans (normalizedSigma d A)).trans
    (Equiv.ofBijective _ (normalized_bijective d))

theorem chartPoints_apply (x : OpenPoint d A) (y : affineValues d A x) :
    (chartPoints d A ⟨x,y⟩).val.val =
      LocalTotal.localClass ⟨(openEquiv d A x).val,(atPointEquiv d A x y).val⟩ := rfl

theorem chart_specialization (x : OpenPoint d A) :
    letI := x.val.toRingHom.toAlgebra
    ∃ e : A ⊗[BaseRing d] ChartAlgebra (chartForm d) ≃ₐ[A]
        ChartAlgebra (openEquiv d A x).val.form,
      ∀ (a : A) p, e (a ⊗ₜ[BaseRing d] quotient (chartForm d) p) =
        quotient (openEquiv d A x).val.form (a • map x.val.toRingHom p) :=
  letI := x.val.toRingHom.toAlgebra
  ⟨baseChange (chartForm d),baseChange_apply (chartForm d)⟩

end NcCubic.Paper.Family
