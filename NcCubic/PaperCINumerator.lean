/- Quotient rule in the polynomial numerators of homogeneous
fractions. This makes Poisson stability of a homogeneous ideal
visible before localization. -/
module
public import NcCubic.PaperCICone
public import NcCubic.Geometry.HomogeneousBasicBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian.Solution
open LowTwist Geometry HomogeneousBasic MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} {Z : Variety r n} (P : Solution Z)

theorem numerator (h a b : S r) (u v : ℕ) :
    bracketNumerator P.q h a b u v =
      h * (h * bracketFromCoefficients P.q a b -
        C (u : ℂ) * a * bracketFromCoefficients P.q h b) -
      C (v : ℂ) * b * (h * bracketFromCoefficients P.q a h -
        C (u : ℂ) * a * bracketFromCoefficients P.q h h) := by
  simp only [bracketNumerator,derivativeNumerator,bracketFromCoefficients,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem numerator_mem (h a b : S r) (u v : ℕ) (hb : b ∈ Z.ideal.toIdeal) :
    bracketNumerator P.q h a b u v ∈ Z.ideal.toIdeal := by
  rw [P.numerator]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _
    (Ideal.mul_mem_left _ _ (P.stable a b hb))
    (Ideal.mul_mem_left _ _ (P.stable h b hb))))
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hb))

theorem numerator_nonzero :
    eval P.x.coord (bracketNumerator P.q (X P.a) (X P.j) (X P.k) 1 1) ≠ 0 := by
  have h (l : Idx r) : P.q l P.a = 0 := by rw [P.skew,P.casimir,neg_zero]
  simpa [P.numerator,JacobiCriterion.bracket_coordinates,h,P.casimir]
    using mul_ne_zero P.chart (mul_ne_zero P.chart P.nonzero)

end NcCubic.Paper.CIJacobian.Solution
