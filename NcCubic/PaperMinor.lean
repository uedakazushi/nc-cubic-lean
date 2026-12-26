/- A-v66, Lemma ne:rank. -/
module

public import NcCubic.PaperMinorRank
public import NcCubic.Divergence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

@[expose] public section
noncomputable section

namespace NcCubic.Paper
open Module MvPolynomial
namespace Nonelliptic
open JacobiCriterion

/-- Recover the actual coordinate Jacobiators from the equations on
trivectors, without a scalar or sign ambiguity. -/
theorem jacobi_equations (ε : Kind) (T : Trivector 7) (i : Col) :
    jacobiArray (contractionCoefficients (cubic ε) T)
      (triple i).1 (triple i).2.1 (triple i).2.2 =
    ∑ a, pderiv a (cubic ε) * ∑ ℓ, X ℓ * C (equation ε T (i,a,ℓ)) := by
  rw [jacobiArray, contraction_jacobi_expansion]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply MvPolynomial.funext
  intro v
  have hh := jacobiLinearCoefficient_homogeneous (cubic_homogeneous ε) T
    (triple i).1 (triple i).2.1 (triple i).2.2 a
  rw [CubicDifferential.eval_linear hh v v, map_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [map_mul, eval_X, eval_C]
  simp only [equation, CubicDifferential.eval_linear hh (Pi.single ℓ 1) v]
  simp [Pi.single_apply]

/-- Linearization in the actual space of trivectors. -/
def linearization (ε : Kind) : Trivector 7 →ₗ[ℂ] (Row → ℂ) :=
  LinearMap.pi (mixedLinear ε)

theorem linearization_comp (ε : Kind) :
    (linearization ε).comp tensor = (complexMatrix ε).mulVecLin := by
  apply LinearMap.ext
  intro v
  exact funext fun r => (matrix_apply ε v r).symm

theorem linearization_ker (ε : Kind) : LinearMap.ker (linearization ε) = L := by
  rw [← tensor_kernel ε, ← linearization_comp]
  ext Q
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := tensor_bijective.surjective Q
    exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact h

theorem linearization_rank (ε : Kind) :
    finrank ℂ (LinearMap.range (linearization ε)) = 33 := by
  have h := complex_rank ε
  rw [Matrix.rank, ← linearization_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr tensor_bijective.surjective,
    ← LinearMap.range_eq_map] at h
  exact h

theorem finrank_L : finrank ℂ L = 2 := by
  rw [← tensor_kernel Kind.node, complex_kernel,
    ← (Submodule.equivMapOfInjective tensor tensor_bijective.injective (plane ℂ)).finrank_eq,
    plane_rank]

end Nonelliptic

open Nonelliptic

/-- A-v66, Lemma `ne:rank`. Exact signed determinants in lexicographic
order and the kernel in the original tensor space. -/
def MinorStatement : Prop :=
  Function.Bijective tensor ∧ (∀ v, tensor v = ∑ i, v i • volume i) ∧
  (∀ c, (triple c).1 < (triple c).2.1 ∧ (triple c).2.1 < (triple c).2.2) ∧
  triple 0 = (0,1,2) ∧ triple 31 = (3,4,5) ∧
  StrictMono (code ∘ triple) ∧
  (∀ i j k : Index, i < j → j < k → ∃ c, triple c = (i,j,k)) ∧
  StrictMono selectCol ∧ (∀ c : Col, (∃ j, selectCol j = c) ↔ c ≠ 0 ∧ c ≠ 31) ∧
  finrank ℂ L = 2 ∧
  ∀ ε : Kind,
    (∀ b r ℓ, pderiv ℓ (pderiv r (pderiv b (cubic ε))) = C (third ε b r ℓ : ℂ)) ∧
    (∀ T i, jacobiArray (contractionCoefficients (cubic ε) T)
      (triple i).1 (triple i).2.1 (triple i).2.2 =
      ∑ a, pderiv a (cubic ε) * ∑ ℓ, X ℓ * C (equation ε T (i,a,ℓ))) ∧
    (∀ v row t, equation ε (P₀ + t • tensor v) row = equation ε P₀ row +
      t * (complexMatrix ε).mulVec v row + t ^ 2 * equation ε (tensor v) row) ∧
    StrictMono (rowCode ∘ selectRow ε) ∧
    ((matrix ε).submatrix (selectRow ε) selectCol).det =
      (match ε with | .node => 2 ^ 24 * 3 ^ 12 | .cusp => -(2 ^ 33 * 3 ^ 12)) ∧
    (∀ r, matrix ε r 0 = 0 ∧ matrix ε r 31 = 0) ∧
    (matrix ε).rank = 33 ∧ LinearMap.ker (matrix ε).mulVecLin = plane ℤ ∧
    (complexMatrix ε).rank = 33 ∧ LinearMap.ker (complexMatrix ε).mulVecLin = plane ℂ ∧
    (linearization ε).comp tensor = (complexMatrix ε).mulVecLin ∧
    finrank ℂ (LinearMap.range (linearization ε)) = 33 ∧
    LinearMap.ker (linearization ε) = L

theorem minor : MinorStatement :=
  ⟨tensor_bijective, tensor_apply, triple_sorted, rfl, rfl, triple_mono, triple_surjective, selectCol_mono,
    selectCol_exact, finrank_L, fun ε =>
      ⟨third_polynomial ε, jacobi_equations ε, matrix_linearization ε, selectRow_mono ε, det_minor ε,
        zero_columns ε, integer_rank ε, integer_kernel ε, complex_rank ε, complex_kernel ε,
        linearization_comp ε, linearization_rank ε, linearization_ker ε⟩⟩

end NcCubic.Paper
