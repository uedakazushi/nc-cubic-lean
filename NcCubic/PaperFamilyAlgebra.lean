/- The affine scheme of solutions with a chosen generator of the
tautological line. Its coordinate algebra is finitely presented and
its actual tensor product commutes with arbitrary change of base. -/
module
public import NcCubic.PaperFamilyProjective
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.FinitePresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial
open scoped TensorProduct

variable {N : ℕ} {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

abbrev ChartAlgebra (F : Form N A) := Parameters N A ⧸ universalIdeal F
abbrev quotient (F : Form N A) := Ideal.Quotient.mkₐ A (universalIdeal F)

theorem chart_finite (F : Form N A) : Algebra.FinitePresentation A (ChartAlgebra F) := by
  have : Algebra.FinitePresentation A (Parameters N A) :=
    Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  exact Algebra.FinitePresentation.quotient (equationsIdeal_fg _ _)

section Base
variable [Algebra A B]

theorem extended_ideal (F : Form N A) :
    universalIdeal (map (algebraMap A B) F) =
      ((universalIdeal F).map (Algebra.TensorProduct.includeRight (A := B) (R := A)).toRingHom).map
        (algebraTensorAlgEquiv (σ := Variables N) A B).toRingEquiv.toRingHom := by
  rw [universalIdeal_map,Ideal.map_map]
  apply congrArg (fun f : Parameters N A →+* Parameters N B => Ideal.map f (universalIdeal F))
  apply RingHom.ext
  intro p
  change map (algebraMap A B) p = algebraTensorAlgEquiv A B (1 ⊗ₜ[A] p)
  rw [algebraTensorAlgEquiv_tmul,one_smul]

def baseChange (F : Form N A) :
    B ⊗[A] ChartAlgebra F ≃ₐ[B] ChartAlgebra (map (algebraMap A B) F) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := A) B _ B (universalIdeal F)).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv A B) (extended_ideal F))

theorem baseChange_apply (F : Form N A) (b : B) (p : Parameters N A) :
    baseChange F (b ⊗ₜ[A] quotient F p) =
      quotient (map (algebraMap A B) F) (b • map (algebraMap A B) p) := by
  rw [← algebraTensorAlgEquiv_tmul]
  rfl

def solutions (F : Form N A) :
    (ChartAlgebra F →ₐ[A] B) ≃ {P : Exterior N B // Jacobi (map (algebraMap A B) F) P} :=
  pointsEquiv F

theorem solutions_apply (F : Form N A) (x : ChartAlgebra F →ₐ[A] B) :
    (solutions F x).val = parametersEquiv N A B (x.comp (quotient F)) := rfl

variable [Algebra A D]

theorem parameters_comp (g : B →ₐ[A] D) (x : Parameters N A →ₐ[A] B) :
    parametersEquiv N A D (g.comp x) = tensorBase g.toRingHom (parametersEquiv N A B x) := by
  simp only [parametersEquiv,tensorBase,Equiv.coe_fn_mk,LinearEquiv.apply_symm_apply]
  rfl

theorem solutions_comp (F : Form N A) (g : B →ₐ[A] D) (x : ChartAlgebra F →ₐ[A] B) :
    (solutions F (g.comp x)).val = tensorBase g.toRingHom (solutions F x).val :=
  parameters_comp g (x.comp (quotient F))

end Base
end NcCubic.Paper.Family
