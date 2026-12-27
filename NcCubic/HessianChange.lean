/- A-v66, ex:pg-reducible-hessian-no-rank-four. The Hessian system, its simultaneous symmetrizers
and all ranks of idempotents under linear changes of coordinates. -/
module
public import NcCubic.HessianProjector
public import NcCubic.PaperFamilyVariables

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianProjector
open Matrix MvPolynomial Family
variable {N : ℕ} (g : GLN N ℂ) (F : CubicPolynomial N)

theorem eval_pullback (y : CoordinateSpace N) :
    eval y (transform g⁻¹ F) = eval (g.val *ᵥ y) F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [transform_C,eval_C,eval_C]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,transform_X,eval_X,inv_inv]
    simp only [linearForm,map_sum,map_mul,eval_C,eval_X,mulVec,dotProduct]

theorem Hess_pullback (y : CoordinateSpace N) :
    Hess (transform g⁻¹ F) y = g.valᵀ * Hess F (g.val *ᵥ y) * g.val := by
  ext i j
  simp only [Hess,of_apply,transform_deriv,map_sum,pderiv_mul,pderiv_C,mul_zero,add_zero,
    map_mul,eval_pullback,eval_C,inv_inv,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg (· * _) (mul_comm _ _)

theorem rank_pullback (y : CoordinateSpace N) :
    (Hess (transform g⁻¹ F) y).rank = (Hess F (g.val *ᵥ y)).rank := by
  have h : IsUnit g.val.det := (isUnit_iff_isUnit_det _).mp g.isUnit
  rw [Hess_pullback,rank_mul_eq_left_of_isUnit_det _ _ h,
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact h)]

variable (T : Matrix (Fin N) (Fin N) ℂ)

def conjugate := (g⁻¹).val * T * g.val

theorem pullback_mem (h : T ∈ Algebra F) :
    conjugate g T ∈ Algebra (transform g⁻¹ F) := by
  intro p
  rw [Hess_pullback,conjugate,transpose_mul,transpose_mul]
  have e : (g⁻¹).valᵀ * g.valᵀ = 1 := by
    rw [← transpose_mul,Units.mul_inv,transpose_one]
  simp only [mul_assoc]
  rw [← mul_assoc g.val,Units.mul_inv,one_mul,← mul_assoc (g⁻¹).valᵀ,e,one_mul,
    ← mul_assoc (Hess _ _),h,mul_assoc]

theorem unchange : conjugate g⁻¹ (conjugate g T) = T := by
  rw [conjugate,conjugate,inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,
    mul_assoc,Units.mul_inv,mul_one]


theorem pullback_iff :
    conjugate g T ∈ Algebra (transform g⁻¹ F) ↔ T ∈ Algebra F := by
  refine ⟨fun h => ?_,pullback_mem g F T⟩
  have hp := pullback_mem g⁻¹ _ _ h
  rwa [unchange,inv_inv,← AlgHom.comp_apply,← transform_mul,mul_inv_cancel,transform_one,
    AlgHom.id_apply] at hp

theorem algebra_pullback :
    Algebra (transform g⁻¹ F) = conjugate g '' Algebra F := by
  ext T
  constructor
  · intro h
    refine ⟨conjugate g⁻¹ T,?_,by simpa only [inv_inv] using unchange g⁻¹ T⟩
    rw [← pullback_iff g]
    simpa only [inv_inv] using (show conjugate (g⁻¹)⁻¹ (conjugate g⁻¹ T) ∈
      Algebra (transform g⁻¹ F) from (unchange g⁻¹ T).symm ▸ h)
  · rintro ⟨S,hs,rfl⟩
    exact pullback_mem g _ _ hs

theorem conjugate_rank : (conjugate g T).rank = T.rank := by
  rw [conjugate,rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp g.isUnit),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (g⁻¹).isUnit)]

theorem conjugate_square :
    conjugate g T * conjugate g T = conjugate g (T*T) := by
  simp only [conjugate,mul_assoc]
  rw [← mul_assoc g.val,Units.mul_inv,one_mul]

theorem idempotent_iff :
    conjugate g T * conjugate g T = conjugate g T ↔ T*T = T := by
  rw [conjugate_square]
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [unchange] using congrArg (conjugate g⁻¹) h

theorem projector_ranks :
    {r : ℕ | ∃ T ∈ Algebra (transform g⁻¹ F), T*T = T ∧ T.rank = r} =
    {r : ℕ | ∃ T ∈ Algebra F, T*T = T ∧ T.rank = r} := by
  rw [algebra_pullback]
  ext r
  simp only [Set.mem_ofPred_eq,Set.exists_mem_image,idempotent_iff,conjugate_rank]

end NcCubic.Paper.HessianProjector
