/- Independent linear terms of the allowed cubic parameters. -/
module
public import NcCubic.PaperRelativeParameters

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family Module
attribute [local instance] coeffFintype
variable {N k m : ℕ} {σ : Type} (e : Fin N ≃ BlockIndex k m)

def includeAllowed : Allowed k m →ₗ[ℂ] (Coeff N → ℂ) where
  toFun p := coefficients (substitute e (1 : Square N ℂ) (pack k m p))
  map_add' p q := by ext; simp [coefficients]
  map_smul' t p := by ext; simp [coefficients]

theorem includeAllowed_injective : Function.Injective (includeAllowed e) := by
  intro p q hp
  have he := congrArg ofCoeffs hp
  change ofCoeffs (coefficients (substitute e (1 : Square N ℂ) (pack k m p))) =
    ofCoeffs (coefficients (substitute e (1 : Square N ℂ) (pack k m q))) at he
  rw [ofCoeffs_coefficients (substitute_degree e _ (pack_degree p)),
    ofCoeffs_coefficients (substitute_degree e _ (pack_degree q)),substitute_one,
    substitute_one] at he
  exact pack_injective k m (rename_injective _ e.symm.injective he)

def encoded : (Weight k m → ℂ) →ₗ[ℂ] (Coeff N → ℂ) :=
  (includeAllowed e).comp (allowedBasis k m).equivFun.symm.toLinearMap

def selector (j : Weight k m) : (Coeff N → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp (encoded e).leftInverse

theorem selector_apply (j : Weight k m) (p : Allowed k m) :
    selector e j (includeAllowed e p) = (allowedBasis k m).repr p j := by
  have hi : Function.Injective (encoded e) :=
    (includeAllowed_injective e).comp (allowedBasis k m).equivFun.symm.injective
  have he : includeAllowed e p = encoded e ((allowedBasis k m).equivFun p) := by
    simp [encoded]
  rw [selector,LinearMap.comp_apply,he,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hi)]
  rfl

def weightedCoordinate (j : Weight k m) : Ambient N :=
  ∑ d : Coeff N, algebraMap ℂ (Ambient N) (selector e j (Pi.basisFun ℂ _ d)) * C (X d)

variable (M : Square N (RingOf σ k m))

theorem coefficient_model (d : Coeff N) :
    coefficients (model e M) d =
      ∑ i, X (.inr i) * coefficients (substitute e M (pack k m (allowedBasis k m i))) d := by
  simp only [coefficients,model,coeff_sum,coeff_C_mul]

theorem pull_weighted (j : Weight k m) :
    pull e M (weightedCoordinate e j) = ∑ d : Coeff N,
      C (selector e j (Pi.basisFun ℂ _ d)) * coefficients (model e M) d := by
  simp only [weightedCoordinate,map_sum,map_mul,AlgHom.commutes,pull,evaluate_C]
  rfl

theorem zero_weighted (j : Weight k m) : eval 0 (pull e M (weightedCoordinate e j)) = 0 := by
  simp [pull_weighted,coefficient_model]

variable [DecidableEq σ]

theorem derivative_model (hM : value M 0 = 1) (a : Free σ k m) (d : Coeff N) :
    eval 0 (pderiv a (coefficients (model e M) d)) =
      (match a with
      | .inl _ => 0
      | .inr i => includeAllowed e (allowedBasis k m i) d) := by
  have he (i : Weight k m) :
      eval 0 (coefficients (substitute e M (pack k m (allowedBasis k m i))) d) =
        includeAllowed e (allowedBasis k m i) d := by
    rw [coefficients,← coeff_map]
    change (mapAlgHom (aeval (0 : Input σ k m)) _).coeff _ = _
    rw [substitute_map]
    change (substitute e (value M 0) _).coeff _ = _
    rw [hM]
    rfl
  rw [coefficient_model]
  simp only [map_sum,pderiv_mul,pderiv_X,map_add,map_mul,eval_X,Pi.zero_apply,
    zero_mul,Pi.single_apply,apply_ite (eval _),map_one,map_zero,he]
  cases a <;> simp [ite_mul]

theorem derivative_weighted (hM : value M 0 = 1) (a : Free σ k m) (j : Weight k m) :
    eval 0 (pderiv a (pull e M (weightedCoordinate e j))) = if a = .inr j then 1 else 0 := by
  rw [pull_weighted]
  simp only [map_sum,pderiv_C_mul,map_mul,eval_C,derivative_model e M hM]
  cases a with
  | inl a => simp
  | inr i =>
    have he := congrArg (selector e j)
      ((Pi.basisFun ℂ _).sum_repr (includeAllowed e (allowedBasis k m i)))
    simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,selector_apply,
      Basis.repr_self,Finsupp.single_apply] at he
    simp only [Sum.inr.injEq]
    rw [← he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end NcCubic.Paper.Relative
