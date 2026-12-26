/- A bivector in projective coordinates has cubic alternating readout
y_i {y_j,y_k} + cyclic, where y is any normalized homogeneous coordinate
system. The two syzygies express the Euler relation and tangency. -/
module
public import NcCubic.PaperFamilyOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

abbrev TripleForm (N : ℕ) (A : Type*) [CommRing A] := Array3 N (Form N A)
abbrev QuadForm (N : ℕ) (A : Type*) [CommRing A] := Fin N → TripleForm N A

structure Readout (F : Form N A) (T : TripleForm N A) : Prop where
  alt : Alternating T
  degree : ∀ i j k, (T i j k).IsHomogeneous 3
  wedge : ∀ i j k l, F ∣ eulerWedge3 T i j k l
  tangent : ∀ i j, F ∣ gradientContract3 F T i j

theorem Equation.degree_of_mul (F : Equation N A) (hN : 0 < N) {d : ℕ} {p : Form N A}
    (hp : (F.form * p).IsHomogeneous (3+d)) : p.IsHomogeneous d := by
  have he : p = homogeneousComponent d p := by
    apply F.mul_injective hN
    exact (homogeneousComponent_eq_self hp).symm.trans
      (Geometry.homogeneousComponent_mul_homogeneous_left p F.homogeneous)
  rw [he]
  exact homogeneousComponent_isHomogeneous _ _

theorem grad_grad [Algebra ℂ A] (F : Form N A) (T : TripleForm N A) (hs : Alternating T)
    (j : Fin N) : ∑ i, gradientContract3 F T i j * pderiv i F = 0 := by
  simp only [gradientContract3, Finset.sum_mul]
  apply sum_skew
  intro i a
  rw [hs.first a i j]
  ring

theorem div_grad [Algebra ℂ A] (F : Form N A) (T : TripleForm N A) (hs : Alternating T)
    (j : Fin N) :
    divergence2 (gradientContract3 F T) j = -(∑ i, divergence3 T i j * pderiv i F) := by
  have hA : (∑ i, ∑ a, pderiv i (pderiv a F) * T a i j) = 0 := by
    apply sum_skew
    intro i a
    rw [hs.first a i j,pderiv_comm,mul_neg]
  simp only [divergence2,gradientContract3,map_sum,pderiv_mul,Finset.sum_add_distrib,hA,zero_add,
    divergence3,Finset.sum_mul,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [hs.first a i j,map_neg,mul_neg,mul_comm]

theorem gradient_wedge (F : Form N A) (hF : F.IsHomogeneous 3)
    (T : TripleForm N A) (i j k : Fin N) :
    gradientContract4 F (eulerWedge3 T) i j k =
      3 * F * T i j k - eulerWedge2 (gradientContract3 F T) i j k := by
  simp only [gradientContract4, eulerWedge3, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have he : (∑ a, pderiv a F * (X a * T i j k)) = 3*F*T i j k := by
    calc
      _ = (∑ a, X a*pderiv a F)*T i j k := by
        simp only [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by rw [hF.sum_X_mul_pderiv]; simp [nsmul_eq_mul]
  have hz (u v w : Fin N) : (∑ a, pderiv a F * (X u * T a v w)) =
      X u * gradientContract3 F T v w := by
    simp only [gradientContract3, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [he,hz,hz,hz,eulerWedge2]
  ring

theorem euler_congruence (F : Equation N A) (hN : 0 < N) (T : TripleForm N A)
    (ha : Alternating T) (hd : ∀ i j k, (T i j k).IsHomogeneous 3)
    (Q : QuadForm N A) (B : Pair N A)
    (hQ : ∀ a b c d, eulerWedge3 T a b c d = F.form * Q a b c d)
    (hB : ∀ a b, gradientContract3 F.form T a b = F.form * B a b)
    (i j k : Fin N) :
    ((N : Form N A)-3) * T i j k =
      eulerWedge2 (divergence3 T - B) i j k + F.form * divergence4 Q i j k := by
  have he : eulerWedge3 T = fun a b c d => F.form * Q a b c d :=
    funext fun a => funext fun b => funext fun c => funext (hQ a b c)
  have hg : gradientContract4 F.form Q i j k = 3*T i j k - eulerWedge2 B i j k := by
    have hh := gradient_wedge F.form F.homogeneous T i j k
    rw [he,gradientContract4_mul,eulerWedge2,hB,hB,hB] at hh
    apply F.mul_injective hN
    dsimp only
    rw [hh,eulerWedge2]
    ring
  have hh := congrArg (fun V => divergence4 V i j k) he
  rw [divergence4_eulerWedge3 T ha.first ha.cycle hd,divergence4_mul,hg] at hh
  simp only [eulerWedge2,Pi.sub_apply,nsmul_eq_mul] at hh ⊢
  linear_combination hh

end NcCubic.Paper.Family
