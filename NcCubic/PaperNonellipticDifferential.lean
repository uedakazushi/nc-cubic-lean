/- The mixed Schouten operation has the same kernel as the certified
integer matrix, including every ordered coordinate of the operation. -/
module

public import NcCubic.PaperNonellipticPlane
public import NcCubic.PaperNonellipticMixed

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open JacobiCriterion

theorem member_iff (P : Trivector 7) : P ∈ L ↔ ∃ w, member w = P := by
  rw [← tensor_kernel Kind.node, complex_kernel, ← plane_range]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(tensor_planeMap w).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,tensor_planeMap w⟩

theorem P₀_mem : P₀ ∈ L :=
  (member_iff _).mpr ⟨![1,1],(tensor_planeMap _).symm.trans tensor_v₀⟩

variable (ε : Kind)

theorem mixed_residual (Q : Trivector 7) (i : Col) :
    Schouten.coefficients (contractionCoefficients (cubic ε) P₀)
      (contractionCoefficients (cubic ε) Q) (triple i).1 (triple i).2.1 (triple i).2.2 =
        residual ε i (linearization ε Q) := by
  rw [Schouten.coefficients_eq_polarization, ← JacobiRestriction.contraction_add,
    jacobi_equations, jacobi_equations, jacobi_equations]
  have hh : equation ε (P₀ + Q) = equation ε P₀ + linearization ε Q + equation ε Q := by
    funext row
    have h := equation_linearization ε Q row 1
    rw [one_smul, one_mul, one_pow, one_mul] at h
    exact h
  change residual ε i (equation ε (P₀+Q)) - residual ε i (equation ε P₀) -
    residual ε i (equation ε Q) = _
  rw [hh, map_add, map_add]
  abel

theorem jacobiArray_L (P : Trivector 7) (hP : P ∈ L) (i j k : Index) :
    jacobiArray (contractionCoefficients (cubic ε) P) i j k = 0 := by
  obtain ⟨w,rfl⟩ := (member_iff P).mp hP
  exact (satisfiesJacobi_iff_coordinates _ (contraction_skew _ _)).mp (plane_jacobi ε w) i j k

theorem mixed_L_iff (Q : Trivector 7) :
    Schouten.coefficients (contractionCoefficients (cubic ε) P₀)
      (contractionCoefficients (cubic ε) Q) = 0 ↔ Q ∈ L := by
  constructor
  · intro h
    rw [← linearization_ker ε, LinearMap.mem_ker]
    apply residual_injective ε
    intro i
    rw [← mixed_residual, h]
    rfl
  · intro h
    funext i j k
    rw [Schouten.coefficients_eq_polarization, ← JacobiRestriction.contraction_add,
      jacobiArray_L ε _ (L.add_mem P₀_mem h), jacobiArray_L ε _ P₀_mem,
      jacobiArray_L ε _ h, sub_zero, sub_zero]
    rfl

end NcCubic.Paper.Nonelliptic
