/- Degree and normalization of the Jacobian coefficients. -/
module

public import NcCubic.PaperCIPolynomial

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial Matrix
variable {N : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem det_degree (A : Matrix I I (CubicPolynomial N)) (n : I → ℕ)
    (ha : ∀ i j, (A i j).IsHomogeneous (n i)) :
    A.det.IsHomogeneous (∑ i, n i) := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have h := IsHomogeneous.prod Finset.univ (fun i => A (σ i) i)
    (fun i => n (σ i)) (fun i _ => ha (σ i) i)
  rw [Equiv.sum_comp σ n] at h
  exact (homogeneousSubmodule (Fin N) ℂ (∑ i, n i)).toAddSubgroup.zsmul_mem h _

variable (F : I → CubicPolynomial N) (d : L I → Fin N) (c : CubicPolynomial N)

theorem homogeneous (n : I → ℕ) (hf : ∀ i, (F i).IsHomogeneous (n i)) (k : ℕ)
    (hc : c.IsHomogeneous k) (a b : Fin N) :
    (coefficients (induced F d c) a b).IsHomogeneous (k + ∑ i, (n i - 1)) := by
  let A := Matrix.of (Sum.elim (row d ∘ F) ![row d (X a),row d (X b)])
  let m : L I → ℕ := Sum.elim (fun i => n i - 1) (fun _ => 0)
  have hm (i j : L I) : (A i j).IsHomogeneous (m i) := by
    rcases i with i|i
    · exact (hf i).pderiv
    · fin_cases i
      · exact (isHomogeneous_X ℂ a).pderiv
      · exact (isHomogeneous_X ℂ b).pderiv
  have he : ∑ i, m i = ∑ i, (n i - 1) := by simp [m,Fintype.sum_sum_type]
  rw [← he]
  exact hc.mul (det_degree A m hm)

omit [Fintype I] in
theorem row_selected (hd : Function.Injective d) (j : L I) :
    row d (X (d j)) = Pi.single j 1 := by
  funext i
  simp only [row,pderiv_X,Pi.single_apply,hd.eq_iff,eq_comm]

theorem selected (hd : Function.Injective d) :
    coefficients (induced F d c) (d (.inr 0)) (d (.inr 1)) =
      c * (Matrix.of fun i j => pderiv (d (.inl j)) (F i)).det := by
  change raw F d c _ _ = _
  rw [raw,row_selected d hd,row_selected d hd,border_single]
  rfl

end NcCubic.Paper.CIJacobian
