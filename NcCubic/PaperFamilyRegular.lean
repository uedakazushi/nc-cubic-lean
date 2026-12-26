/- In every residue field the data defining the smooth open imply
that the gradient has maximal radical, without needing algebraic
closedness of the residue field. -/
module
public import NcCubic.PaperFamilyEquation
public import NcCubic.GradientRegularity

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {K : Type*} [Field K]

theorem origin_mem (J : Ideal (Form N K)) (hj : ∀ i, X i ∈ J) (p : Form N K) :
    p - C (constantCoeff p) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i _ =>
    simp only [map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero]
    exact J.mul_mem_left _ (hj i)

namespace Equation
variable (F : Equation N K)

theorem radical_maximal : (gradientIdeal F.form).radical.IsMaximal := by
  let J := RingHom.ker (constantCoeff : Form N K →+* K)
  have hj : J.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a,constantCoeff_C _ _⟩)
  suffices he : (gradientIdeal F.form).radical = J by rw [he]; exact hj
  apply le_antisymm
  · rw [hj.isPrime.radical_le_iff,gradient_le_iff]
    intro i
    exact (F.homogeneous.pderiv (i := i)).coeff_eq_zero (by simp)
  · intro p hp
    have h0 : constantCoeff p = 0 := hp
    simpa only [h0,map_zero,sub_zero] using origin_mem _ F.smooth p

theorem gradient_regular : Koszul.IsH1Regular (fun i => pderiv i F.form) := by
  have hrad := F.radical_maximal
  have hne : gradientIdeal F.form ≠ ⊤ := fun h => hrad.ne_top (Ideal.radical_eq_top.mpr h)
  have hdim : ringKrullDim (Form N K ⧸ gradientIdeal F.form) = 0 := by
    let : Nontrivial (Form N K ⧸ gradientIdeal F.form) :=
      Ideal.Quotient.nontrivial_iff.mpr hne
    apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
    apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
    intro P hP
    have hp := hP.1.1
    rw [← hrad.eq_of_le hp.ne_top (hp.radical_le_iff.mpr hP.1.2)]
    exact hrad
  exact GradientRegularity.polynomial_h1Regular_of_dimension_zero _ hne hdim

theorem field_gradient_independent (x : Fin N → K)
    (hx : ∑ i, C (x i) * pderiv i F.form = 0) : x = 0 := by
  let g := fun i => pderiv i F.form
  have hg : ∀ i, (g i).IsHomogeneous 2 := fun i => F.homogeneous.pderiv
  let a : Fin N → Form N K := fun i => C (x i)
  have ha : ∀ i, (a i).totalDegree < 2 := by intro i; simp [a]
  have hh := (Koszul.isH1Regular_iff_forall g).mp F.gradient_regular a hx
  have hz : a = 0 := GradientSyzygy.eq_zero_of_mem_relation_span_of_totalDegree_lt g hg hh ha
  funext i
  apply C_injective (Fin N) K
  rw [Pi.zero_apply,map_zero]
  exact congrFun hz i

end Equation
end NcCubic.Paper.Family
