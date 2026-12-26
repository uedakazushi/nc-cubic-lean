/- Copyright (c) 2026 nc-cubic contributors. All rights reserved.
Generalization of Divergence and EulerJacobiLift to arbitrary commutative complex algebras. -/
module
public import NcCubic.PaperFamilyHorizontal
public import NcCubic.Geometry.HomogeneousDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

/-- Coordinate divergence of a polynomial bivector, with the contracted index first. -/
def divergence2 (q : Fin N → Fin N → Form N A) (j : Fin N) :=
  ∑ a, pderiv a (q a j)

/-- Coordinate divergence of a polynomial trivector. -/
def divergence3 (J : Fin N → Fin N → Fin N → Form N A)
    (i j : Fin N) := ∑ a, pderiv a (J a i j)

/-- Exterior product with the Euler vector field in degree one. -/
def eulerWedge1 (v : Fin N → Form N A) (i j : Fin N) :=
  X i * v j - X j * v i

/-- Exterior product with the Euler vector field in degree two. -/
def eulerWedge2 (B : Fin N → Fin N → Form N A) (i j k : Fin N) :=
  X i * B j k - X j * B i k + X k * B i j

/-- Constant alternating trivectors contracted with a gradient are divergence-free. -/
theorem divergence2_contraction [Algebra ℂ A] (F : Form N A) (P : Exterior N A)
    (j : Fin N) : divergence2 (contraction F (ordered P)) j = 0 := by
  apply two_cancel
  simp only [divergence2, contraction, map_sum, pderiv_mul,
    pderiv_C, zero_mul, zero_add]
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [(ordered_alternating P).reverse, map_neg, pderiv_comm]
  ring

/-- Euler's divergence identity for a homogeneous quadratic bivector.
All coefficients are explicit; no geometric lift is assumed. -/
theorem divergence3_eulerWedge2
    (B : Fin N → Fin N → Form N A)
    (hskew : ∀ i j, B j i = -B i j)
    (hdegree : ∀ i j, (B i j).IsHomogeneous 2) (i j : Fin N) :
    divergence3 (eulerWedge2 B) i j =
      N • B i j - eulerWedge1 (divergence2 B) i j := by
  classical
  simp only [divergence3, eulerWedge2, map_add, map_sub, pderiv_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [pderiv_X_self, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hfirst : ∑ a : Fin N, X a * pderiv a (B i j) = 2 • B i j :=
    (hdegree i j).sum_X_mul_pderiv
  have hi : ∑ a : Fin N, pderiv a (X i) * B a j = B i j := by
    simp [pderiv_X, Pi.single_apply]
  have hj : ∑ a : Fin N, pderiv a (X j) * B a i = B j i := by
    simp [pderiv_X, Pi.single_apply]
  rw [hfirst, hi, hj, hskew]
  simp only [divergence2, eulerWedge1, Finset.mul_sum, nsmul_eq_mul]
  ring

def gradientContract3 (F : Form N A)
    (J : Fin N → Fin N → Fin N → Form N A) (i j : Fin N) :=
  ∑ a, pderiv a F * J a i j

/-- Euler wedge contraction on a bivector annihilating the gradient. -/
theorem gradientContract3_eulerWedge2 (F : Form N A)
    (hF : F.IsHomogeneous 3) (B : Fin N → Fin N → Form N A)
    (hcasimir : ∀ j, ∑ a, B a j * pderiv a F = 0) (i j : Fin N) :
    gradientContract3 F (eulerWedge2 B) i j = 3 * F * B i j := by
  classical
  have hc (j) : ∑ a, pderiv a F * B a j = 0 := by
    simpa only [mul_comm] using hcasimir j
  simp only [gradientContract3, eulerWedge2, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm : (∑ a, pderiv a F * (X a * B i j)) = 3 * F * B i j := by
    calc
      _ = (∑ a, X a * pderiv a F) * B i j := by
        simp only [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by rw [hF.sum_X_mul_pderiv]; simp [nsmul_eq_mul]
  have ht (u v) : (∑ a, pderiv a F * (X u * B a v)) = 0 := by
    calc
      _ = X u * ∑ a, pderiv a F * B a v := by
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = 0 := by rw [hc, mul_zero]
  rw [hterm, ht, ht, sub_zero, add_zero]

theorem gradientContract3_mul (F c : Form N A)
    (A : Fin N → Fin N → Fin N → Form N A) (i j : Fin N) :
    gradientContract3 F (fun a b d => c * A a b d) i j =
      c * gradientContract3 F A i j := by
  simp [gradientContract3, Finset.mul_sum, mul_left_comm]

/-- Exterior product of the Euler field with a polynomial trivector. -/
def eulerWedge3 (J : Fin N → Fin N → Fin N → Form N A) (i j k l : Fin N) :=
  X i * J j k l - X j * J i k l + X k * J i j l - X l * J i j k

def divergence4 (Q : Fin N → Fin N → Fin N → Fin N → Form N A)
    (i j k : Fin N) := ∑ a, pderiv a (Q a i j k)

def gradientContract4 (F : Form N A)
    (Q : Fin N → Fin N → Fin N → Fin N → Form N A) (i j k : Fin N) :=
  ∑ a, pderiv a F * Q a i j k

/-- The Euler/divergence anticommutator in the cubic trivector strand. -/
theorem divergence4_eulerWedge3
    (J : Fin N → Fin N → Fin N → Form N A)
    (hs : ∀ i j k, J j i k = -J i j k)
    (hc : ∀ i j k, J j k i = J i j k)
    (hd : ∀ i j k, (J i j k).IsHomogeneous 3) (i j k : Fin N) :
    divergence4 (eulerWedge3 J) i j k = N • J i j k - eulerWedge2 (divergence3 J) i j k := by
  classical
  simp only [divergence4, eulerWedge3, map_add, map_sub, pderiv_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [pderiv_X_self, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have he : (∑ a, X a * pderiv a (J i j k)) = 3 • J i j k := (hd i j k).sum_X_mul_pderiv
  have ha (u v w : Fin N) : (∑ a, pderiv a (X u) * J a v w) = J u v w := by
    simp [pderiv_X, Pi.single_apply]
  rw [he, ha, ha, ha, hs i j k, hc j k i, hc i j k]
  simp only [divergence3, eulerWedge2, Finset.mul_sum, nsmul_eq_mul]
  ring

theorem divergence4_mul (F : Form N A)
    (Q : Fin N → Fin N → Fin N → Fin N → Form N A) (i j k : Fin N) :
    divergence4 (fun a b c d => F*Q a b c d) i j k =
      gradientContract4 F Q i j k + F*divergence4 Q i j k := by
  simp [divergence4,gradientContract4,Finset.sum_add_distrib,Finset.mul_sum,mul_comm,add_comm]

theorem gradientContract4_mul (F c : Form N A)
    (Q : Fin N → Fin N → Fin N → Fin N → Form N A) (i j k : Fin N) :
    gradientContract4 F (fun a b d e => c*Q a b d e) i j k =
      c*gradientContract4 F Q i j k := by
  simp [gradientContract4,Finset.mul_sum,mul_left_comm]


end NcCubic.Paper.Family
