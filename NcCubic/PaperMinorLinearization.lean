/- The integer matrix represents the linear term of the Jacobi equations
on the full 35-dimensional space of trivectors. -/
module

public import NcCubic.PaperMinorEntries
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NcCubic.Paper.Nonelliptic
open Kind MvPolynomial JacobiCriterion Module

/-- The coordinate Jacobi equations after collecting gradient factors.
The residual coefficient is a linear form in the seven variables, so its
ℓ-th coefficient is its value on the ℓ-th coordinate vector. -/
def equation (ε : Kind) (T : Trivector 7) (row : Row) : ℂ :=
  let t := triple row.1
  eval (Pi.single row.2.2 1) (jacobiLinearCoefficient (cubic ε) T t.1 t.2.1 t.2.2 row.2.1)

/-- The six summands in (ne:M), prior to evaluating in an exterior basis. -/
def mixed (ε : Kind) (Q : Trivector 7) (row : Row) : ℂ :=
  let i := (triple row.1).1
  let j := (triple row.1).2.1
  let k := (triple row.1).2.2
  let a := row.2.1
  let ℓ := row.2.2
  ∑ r, ∑ b,
    (trivectorCoefficient Q i r a * trivectorCoefficient P₀ j k b +
      trivectorCoefficient P₀ i r a * trivectorCoefficient Q j k b +
      (trivectorCoefficient Q j r a * trivectorCoefficient P₀ k i b +
        trivectorCoefficient P₀ j r a * trivectorCoefficient Q k i b) +
      (trivectorCoefficient Q k r a * trivectorCoefficient P₀ i j b +
        trivectorCoefficient P₀ k r a * trivectorCoefficient Q i j b)) *
      (third ε b r ℓ : ℂ)

theorem coeff_add (P Q : Trivector 7) (i j k : Index) :
    trivectorCoefficient (P + Q) i j k =
      trivectorCoefficient P i j k + trivectorCoefficient Q i j k := rfl

theorem coeff_smul (t : ℂ) (Q : Trivector 7) (i j k : Index) :
    trivectorCoefficient (t • Q) i j k = t * trivectorCoefficient Q i j k := rfl

def mixedLinear (ε : Kind) (row : Row) : Trivector 7 →ₗ[ℂ] ℂ where
  toFun Q := mixed ε Q row
  map_add' := by
    intro Q R
    simp only [mixed, coeff_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    ring
  map_smul' := by
    intro t Q
    simp only [mixed, coeff_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem equation_linearization (ε : Kind) (Q : Trivector 7) (row : Row) (t : ℂ) :
    equation ε (P₀ + t • Q) row =
      equation ε P₀ row + t * mixed ε Q row + t ^ 2 * equation ε Q row := by
  simp only [equation, jacobiLinearCoefficient, map_sum, map_mul, eval_C, coeff_add,
    coeff_smul, ← cast_third, mixed, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem matrix_entry (ε : Kind) (row : Row) (c : Col) :
    (matrix ε row c : ℂ) = mixed ε (volume c) row := by
  simp only [matrix, mixed, Int.cast_add, cast_cyclic, ← Finset.sum_add_distrib, add_mul]

/-- In the increasing exterior basis, the column vector of Q. -/
def tensor : (Col → ℂ) →ₗ[ℂ] Trivector 7 :=
  (Pi.basisFun ℂ Col).constr ℂ volume

theorem tensor_apply (v : Col → ℂ) : tensor v = ∑ i, v i • volume i := by
  simp [tensor, Basis.constr_apply_fintype]

def complexMatrix (ε : Kind) : Matrix Row Col ℂ :=
  (matrix ε).map (fun n => (n : ℂ))

theorem matrix_apply (ε : Kind) (v : Col → ℂ) (row : Row) :
    (complexMatrix ε).mulVec v row = mixed ε (tensor v) row := by
  change (complexMatrix ε).mulVec v row = mixedLinear ε row (tensor v)
  rw [tensor_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul, complexMatrix, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix_entry, mul_comm]
  rfl

theorem matrix_linearization (ε : Kind) (v : Col → ℂ) (row : Row) (t : ℂ) :
    equation ε (P₀ + t • tensor v) row =
      equation ε P₀ row + t * (complexMatrix ε).mulVec v row + t ^ 2 * equation ε (tensor v) row := by
  rw [matrix_apply, equation_linearization]


def coefficient (c : Col) : Trivector 7 →ₗ[ℂ] ℂ :=
  { toFun := fun T => trivectorCoefficient T (triple c).1 (triple c).2.1 (triple c).2.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

set_option maxHeartbeats 1000000 in
theorem coefficient_volume (c j : Col) :
    coefficient c (volume j) = if c = j then 1 else 0 := by
  have he : ∀ s t : Col, (let x := complete (triple t) (triple s).1 (triple s).2.1
    if (triple s).2.2 = x.1 then x.2 else 0) = if s = t then 1 else 0 := by
    decide +kernel
  change trivectorCoefficient (volume j) (triple c).1 (triple c).2.1 (triple c).2.2 = _
  rw [volume_coeff, value]
  simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using
    congrArg (fun n : ℤ => (n : ℂ)) (he c j)

theorem coefficient_tensor (v : Col → ℂ) (c : Col) : coefficient c (tensor v) = v c := by
  simp [tensor_apply, map_sum, coefficient_volume]

theorem tensor_basis (c : Col) : tensor (Pi.single c 1) = volume c := by
  rw [← Pi.basisFun_apply, tensor, Basis.constr_basis]

theorem tensor_bijective : Function.Bijective tensor := by
  let : FiniteDimensional ℂ (Trivector 7) := Module.Finite.of_surjective
    (exteriorTrivectorEquiv 7).toLinearMap (exteriorTrivectorEquiv 7).surjective
  have hi : Function.Injective tensor := by
    intro v w h
    funext c
    rw [← coefficient_tensor v c, ← coefficient_tensor w c, h]
  have hd : finrank ℂ (Col → ℂ) = finrank ℂ (Trivector 7) := by
    rw [← (exteriorTrivectorEquiv 7).finrank_eq, exteriorPower.finrank_eq, finrank_pi,
      finrank_pi, Fintype.card_fin, Fintype.card_fin]
    decide
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

end NcCubic.Paper.Nonelliptic
