/- Uniqueness of the horizontal lift on an arbitrary complex base. -/
module
public import NcCubic.PaperFamilyCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem Horizontal.readout {F : Form N A} (hf : F.IsHomogeneous 3) {q : Pair N A}
    (hq : Horizontal F q) : Readout F (eulerWedge2 q) := by
  constructor
  · constructor <;> intro i j k
    · rw [eulerWedge2,eulerWedge2,hq.skew i j]
      ring
    · rw [eulerWedge2,eulerWedge2,hq.skew j k]
      ring
  · intro i j k
    exact (((isHomogeneous_X A i).mul (hq.degree j k)).sub
      ((isHomogeneous_X A j).mul (hq.degree i k))).add
      ((isHomogeneous_X A k).mul (hq.degree i j))
  · intro i j k l
    refine ⟨0,?_⟩
    simp only [eulerWedge3,eulerWedge2]
    ring
  · intro i j
    rw [gradientContract3_eulerWedge2 F hf q hq.tangent]
    exact ⟨3*q i j,by ring⟩

theorem Horizontal.zero_of_readout {F : Equation N A} (hN : 5 ≤ N)
    {q : Pair N A} (hq : Horizontal F.form q)
    (hz : ∀ i j k, F.form ∣ eulerWedge2 q i j k) : q = 0 := by
  choose T hT using hz
  have ht (i j k : Fin N) : (T i j k).IsHomogeneous 0 := by
    apply F.degree_of_mul (by omega)
    rw [← hT]
    exact (hq.readout F.homogeneous).degree i j k
  have hd (i j k : Fin N) : pderiv i (T i j k) = 0 := by
    have hh : C ((T i j k).coeff 0) = T i j k := by
      rw [← homogeneousComponent_zero, homogeneousComponent_eq_self (ht i j k)]
    rw [←hh,pderiv_C]
  have he : eulerWedge2 q = fun a b c => F.form*T a b c :=
    funext fun a => funext fun b => funext (hT a b)
  funext i j
  have hg : gradientContract3 F.form T i j = 3*q i j := by
    have hh := gradientContract3_eulerWedge2 F.form F.homogeneous q hq.tangent i j
    rw [he,gradientContract3_mul] at hh
    apply F.mul_injective (by omega)
    dsimp only
    rw [hh]
    ring
  have hh := divergence3_eulerWedge2 q hq.skew hq.degree i j
  rw [he] at hh
  have hh' : (N : Form N A) * q i j = gradientContract3 F.form T i j := by
    simpa [divergence3,gradientContract3,eulerWedge1,hq.closed,hd,nsmul_eq_mul,
      mul_comm] using hh.symm
  rw [hg] at hh'
  apply (n_sub_three_unit (A := Form N A) hN).mul_left_cancel
  simp only [Pi.zero_apply,mul_zero]
  linear_combination hh'

theorem Equation.readout_injective (F : Equation N A) (hN : 5 ≤ N)
    {P Q : Exterior N A} (he : ∀ i j k, F.form ∣
      eulerWedge2 (F.contract P) i j k - eulerWedge2 (F.contract Q) i j k) : P = Q := by
  apply F.contract_injective
  apply sub_eq_zero.mp
  apply ((F.contract_horizontal P).sub (F.contract_horizontal Q)).zero_of_readout hN
  intro i j k
  convert he i j k using 1
  simp only [eulerWedge2,Pi.sub_apply]
  ring

theorem Equation.readout_unique (F : Equation N A) (hN : 5 ≤ N)
    (T : TripleForm N A) (ht : Readout F.form T) :
    ∃! P : Exterior N A, ∀ i j k, F.form ∣ T i j k - eulerWedge2 (F.contract P) i j k := by
  obtain ⟨P,hP⟩ := F.readout_exists hN T ht
  refine ⟨P,hP,fun Q hQ => F.readout_injective hN fun i j k => ?_⟩
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (hP i j k) (hQ i j k)

end NcCubic.Paper.Family
