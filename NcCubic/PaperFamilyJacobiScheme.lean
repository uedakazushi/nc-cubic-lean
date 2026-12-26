/- Scheme-theoretic Jacobi equations. For every quotient of the
parameter algebra the actual biderivation on the relative cubic obeys
Jacobi if and only if that quotient kills the universal coefficient
ideal. This characterizes the defining ideal itself. -/
module
public import NcCubic.PaperFamilyGlobalJacobi
public import NcCubic.PaperFamilyTransition
public import NcCubic.PaperFamilySectionBase
public import NcCubic.PaperFamilyChartBase

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open JacobiEquations MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    (F : Equation N A)

theorem le_kernel_iff_poisson [Algebra ℂ B] (hN : 5 ≤ N)
    (P : Exterior N A) (f : A →+* B) :
    equationsIdeal F.form (ordered P) ≤ RingHom.ker f ↔
      ((F.base f).bivector (tensorBase f P)).Poisson := by
  rw [ideal_le_iff,bivector_poisson_iff _ hN]
  rfl

variable [Algebra ℂ A]

def schoutenIdeal (P : Exterior N A) : Ideal A :=
  sInf {I : Ideal A |
    ((F.base (Ideal.Quotient.mk I)).bivector (tensorBase (Ideal.Quotient.mk I) P)).Poisson}

theorem schoutenIdeal_eq (hN : 5 ≤ N) (P : Exterior N A) :
    F.schoutenIdeal P = equationsIdeal F.form (ordered P) := by
  have he (I : Ideal A) :
      ((F.base (Ideal.Quotient.mk I)).bivector (tensorBase (Ideal.Quotient.mk I) P)).Poisson ↔
      equationsIdeal F.form (ordered P) ≤ I := by
    rw [← F.le_kernel_iff_poisson hN,Ideal.mk_ker]
  unfold schoutenIdeal
  exact le_antisymm (sInf_le ((he _).mpr le_rfl)) (le_sInf fun I hI => (he I).mp hI)

theorem universal_schoutenIdeal (hN : 5 ≤ N) :
    (F.base C).schoutenIdeal (Change.genericTensor N A) = universalIdeal F.form := by
  rw [schoutenIdeal_eq _ hN,Change.generic_ordered]
  rfl

def poissonEquiv (hN : 5 ≤ N) :
    {P : Exterior N A // Jacobi F.form P} ≃ {D : Bivector F // D.Poisson} :=
  Equiv.subtypeEquiv (F.representation hN) (fun P => (F.bivector_poisson_iff hN P).symm)

variable [Algebra A B] [Algebra ℂ B]

def representPoisson (hN : 5 ≤ N) :
    (ChartAlgebra F.form →ₐ[A] B) ≃ {D : Bivector (F.base (algebraMap A B)) // D.Poisson} :=
  (solutions F.form).trans ((F.base (algebraMap A B)).poissonEquiv hN)

omit [Algebra ℂ A] in
theorem representPoisson_apply (hN : 5 ≤ N) (f : ChartAlgebra F.form →ₐ[A] B) :
    (F.representPoisson hN f).val =
      (F.base (algebraMap A B)).bivector (parametersEquiv N A B (f.comp (quotient F.form))) := rfl

end NcCubic.Paper.Family.Equation
