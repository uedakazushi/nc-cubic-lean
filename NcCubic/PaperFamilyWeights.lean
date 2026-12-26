/- The two opposite scalar weights on the exterior cube and the
tautological cubic line. -/
module
public import NcCubic.PaperFamilyTensor
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

theorem scalar_entry (u : Aˣ) (i j : Fin N) :
    (scalar N u).val i j = if i = j then (u : A) else 0 := by
  simp [scalar,Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply]

theorem tensorTransform_scalar (u : Aˣ) (P : Exterior N A) :
    tensorTransform (scalar N u) P = (u : A)^3 • P := by
  apply ordered_injective
  funext i j k
  rw [ordered_smul,ordered_transform]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [scalar_entry,ite_true]
        ring
      · intro c _ hc
        simp [scalar_entry,Ne.symm hc]
      · simp
    · intro b _ hb
      simp [scalar_entry,Ne.symm hb]
    · simp
  · intro a _ ha
    simp [scalar_entry,Ne.symm ha]
  · simp

theorem scalar_form (u : Aˣ) (i : Fin N) :
    linearForm (scalar N u).val i = C (u : A) * X i := by
  simp [linearForm,scalar_entry,apply_ite C,ite_mul]

theorem transform_scalar (u : Aˣ) {d : ℕ} {F : Form N A} (h : F.IsHomogeneous d) :
    transform (scalar N u) F = C ((↑u⁻¹ : A)^d) * F := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add F G _ _ hF hG => rw [map_add,hF,hG,mul_add]
  | monomial m a hm =>
    have hd : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hm
    rw [transform,← map_inv,aeval_monomial,monomial_eq,← hd]
    simp only [Finsupp.prod,scalar_form,mul_pow,Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply,map_prod,map_pow,algebraMap_eq]
    ring

end NcCubic.Paper.Family
