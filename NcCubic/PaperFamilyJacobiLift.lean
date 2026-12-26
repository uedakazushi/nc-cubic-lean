/- Euler-wedge divisibility detects the Jacobi equation after any base
change, including nilpotent thickenings. -/
module
public import NcCubic.PaperFamilyJacobiator
public import NcCubic.PaperFamilyCorrection
public import NcCubic.PaperFamilyCovariance
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

theorem cyclic_degree (q : Pair N A)
    (hq : ∀ i j, (q i j).IsHomogeneous 2) (i j k : Fin N) :
    (cyclic q q i j k).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro r _
  exact (((hq i r).mul ((hq j k).pderiv (i := r))).add
    ((hq j r).mul ((hq k i).pderiv (i := r)))).add
    ((hq k r).mul ((hq i j).pderiv (i := r)))

theorem cyclic_alternating (q : Pair N A) (hs : ∀ i j, q j i = -q i j) :
    Alternating (cyclic q q) := by
  constructor <;> intro i j k <;> simp only [cyclic, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro r _ <;>
    rw [hs i k, hs j i, hs k j] <;> simp only [map_neg] <;> ring

variable [Algebra ℂ A]

theorem Equation.euler_lift (F : Equation N A) (hN : 5 ≤ N) (T : TripleForm N A)
    (ha : Alternating T) (hd : ∀ i j k, (T i j k).IsHomogeneous 3)
    (hdiv : ∀ i j, divergence3 T i j = 0)
    (hgrad : ∀ i j, gradientContract3 F.form T i j = 0)
    (hw : ∀ i j k l, F.form ∣ eulerWedge3 T i j k l)
    (a i j : Fin N) : T a i j = 0 := by
  choose Q hQ using hw
  have hT (i j k : Fin N) : F.form ∣ T i j k := by
    obtain ⟨c,hc⟩ := (n_sub_three_unit (A := Form N A) hN).exists_left_inv
    have hh := euler_congruence F (by omega) T ha hd Q 0 hQ
      (by intro a b; simp [hgrad]) i j k
    simp only [sub_zero,eulerWedge2,hdiv,mul_zero,add_zero,zero_add] at hh
    refine ⟨c * divergence4 Q i j k,?_⟩
    calc
      _ = c * (((N : Form N A)-3) * T i j k) := by rw [← mul_assoc,hc,one_mul]
      _ = _ := by rw [hh]; ring
  choose R hR using hT
  have he : T = fun a b c => F.form*R a b c := funext fun a => funext fun b => funext (hR a b)
  have hg : gradientContract3 F.form R i j = 0 := by
    apply F.mul_injective (by omega)
    dsimp only
    rw [mul_zero,← gradientContract3_mul,← he,hgrad]
  have hdR (b : Fin N) : (R b i j).IsHomogeneous 0 := by
    apply F.degree_of_mul (by omega)
    rw [← hR]
    exact hd b i j
  have hc (b : Fin N) : C ((R b i j).coeff 0) = R b i j := by
    rw [← homogeneousComponent_zero, homogeneousComponent_eq_self (hdR b)]
  have hz := F.gradient_independent (fun b => (R b i j).coeff 0) (by
    simp_rw [hc]
    simpa only [gradientContract3,mul_comm] using hg)
  rw [hR,← hc,congrFun hz a]
  simp

theorem Equation.jacobi_iff (F : Equation N A) (hN : 5 ≤ N) (P : Exterior N A) :
    Jacobi F.form P ↔ ∀ i j k l,
      F.form ∣ eulerWedge3 (cyclic (F.contract P) (F.contract P)) i j k l := by
  let q := F.contract P
  have hq := F.contract_horizontal P
  constructor
  · intro h
    have hz (i j k : Fin N) : cyclic q q i j k = 0 :=
      two_cancel (eq_neg_iff_add_eq_zero.mpr (h (i,j,k)))
    intro i j k l
    change F.form ∣ eulerWedge3 (cyclic q q) i j k l
    simp [eulerWedge3,hz]
  · intro hw
    have hz := F.euler_lift hN _ (cyclic_alternating q hq.skew)
      (cyclic_degree q hq.degree) (divergence3_cyclic q hq.skew hq.closed)
      (gradientContract3_cyclic F.form q hq.skew hq.tangent) hw
    rintro ⟨i,j,k⟩
    change cyclic q q i j k + cyclic q q i j k = 0
    rw [hz,add_zero]

end NcCubic.Paper.Family
