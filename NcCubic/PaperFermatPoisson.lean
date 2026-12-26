/- Converse on each big cell, and then on its entire reduced cone.
The vanishing statement is an ideal containment in the original
exterior-cube parameter algebra. -/
module

public import NcCubic.PaperFermatBasis
public import NcCubic.PaperFermatChartInverse

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial
open JacobiRestriction (parameter)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ} (ρ : Partition N) (w : ChartVar ρ → ℂ)

theorem mixed_zero (hw : OpenWeights ρ w) {s t : Fin (count ρ)} (hst : s ≠ t)
    (a b : Fin 3) :
    directionalDerivative (adapted ρ w hw (.inl (s,a)))
      (directionalDerivative (adapted ρ w hw (.inl (t,b))) (cubic N)) = 0 := by
  apply MvPolynomial.funext
  intro p
  rw [BlockHessian.eval_directional_second,map_zero]
  change CubicDifferential.hessian (cubic N) p _ _ = 0
  rw [hessian_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hst' := (partLabel ρ).injective.ne hst
  by_cases hi : owner ρ i = partLabel ρ s
  · simp [row,mask,hi,hst']
  · simp [row,mask,hi]

theorem adapted_sum (hn : 0 < N) (hw : OpenWeights ρ w) :
    ∃ f : Fin (count ρ) → MvPolynomial (Fin 3 ⊕ Fin (center ρ)) ℂ,
      (∀ s, (f s).IsHomogeneous 3) ∧
      polynomialInBasis (cubic N) (adapted ρ w hw) = ∑ s, rename (blockVariable s) (f s) := by
  apply PolynomialBlocks.decomposition_of_mixed_derivatives (parts_pos ρ hn) _
    (BlockHessian.homogeneous_in_basis (homogeneous N) (adapted ρ w hw))
  intro s t hst a b
  have h := congrArg (fun G => polynomialInBasis G (adapted ρ w hw)) (mixed_zero ρ w hw hst a b)
  rw [polynomialInBasis_directionalDerivative,polynomialInBasis_directionalDerivative] at h
  simpa only [polynomialInBasis,map_zero] using h

theorem chart_normal (hn : 0 < N) (hw : OpenWeights ρ w) :
    HasBlockNormalForm (cubic N) (parameter (chart ρ w)) := by
  obtain ⟨f,hf,hs⟩ := adapted_sum ρ w hn hw
  exact ⟨count ρ,center ρ,parts_pos ρ hn,total ρ,adapted ρ w hw,f,hf,adapted_tensor ρ w hw,hs⟩

theorem chart_poisson (hn : 0 < N) (hw : OpenWeights ρ w) :
    poissonIdeal N ≤ RingHom.ker (chart ρ w).toRingHom :=
  (point_iff _).mpr (normalForm_satisfiesJacobi _ _ (chart_normal ρ w hn hw))

/-- Vanishing on all nonzero-pivot complex points implies vanishing
on the entire product of cones. -/
theorem dense_chart (p : Param N)
    (h : ∀ v, OpenWeights ρ v → chart ρ v p = 0) : p ∈ coneIdeal ρ := by
  have he : chartMap ρ p * ∏ B : Part ρ, X (.inl B : ChartVar ρ) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul,map_prod,map_zero]
    by_cases hv : OpenWeights ρ v
    · have ht := h v hv
      rw [← chart_specialize,AlgHom.comp_apply,aeval_eq_eval] at ht
      rw [ht,zero_mul]
    · unfold OpenWeights at hv
      push Not at hv
      obtain ⟨B,hB⟩ := hv
      rw [Finset.prod_eq_zero (Finset.mem_univ B) (by rw [eval_X,hB]),mul_zero]
  have h0 : chartMap ρ p = 0 :=
    (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply chartPullback_injective ρ
  rw [map_zero]
  exact h0

theorem poisson_le_cone (hn : 0 < N) : poissonIdeal N ≤ coneIdeal ρ := by
  intro p hp
  exact dense_chart ρ p (fun v hv => chart_poisson ρ v hn hv hp)

/-- The basic open where all chosen pivot minors are nonzero. -/
def pivotProduct : Param N := ∏ B : Part ρ, u (pivot ρ B)

theorem pivotProduct_not_mem : pivotProduct ρ ∉ coneIdeal ρ := by
  change parametrization ρ (pivotProduct ρ) ≠ 0
  rw [pivotProduct,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun B _ =>
    show parametrization ρ (u (pivot ρ B)) ≠ 0 from
      u_not_mem ρ (inside_pivot ρ B) (pivot ρ B).injective)

theorem pivotProduct_iff (x : Param N →ₐ[ℂ] ℂ) :
    x (pivotProduct ρ) ≠ 0 ↔ ∀ B, x (u (pivot ρ B)) ≠ 0 := by
  simp [pivotProduct,Finset.prod_ne_zero_iff]

end NcCubic.Paper.Fermat
