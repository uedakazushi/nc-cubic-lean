/- Horizontal correction of a projective cubic array, over the original
base algebra. No passage to closed points is made in this construction. -/
module
public import NcCubic.PaperFamilyReadout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

theorem Horizontal.sub {F : Form N A} {q r : Pair N A} (hq : Horizontal F q)
    (hr : Horizontal F r) : Horizontal F (q-r) := by
  constructor
  · intro i j
    simp only [Pi.sub_apply,hq.skew i j,hr.skew i j]
    ring
  · exact fun i j => (hq.degree i j).sub (hr.degree i j)
  · intro j
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,hq.tangent,hr.tangent,sub_zero]

theorem Horizontal.mul {F : Form N A} {q : Pair N A} (hq : Horizontal F q)
    (c : A) : Horizontal F (fun i j => C c * q i j) := by
  constructor
  · intro i j
    rw [hq.skew i j,mul_neg]
  · exact fun i j => (hq.degree i j).C_mul _
  · intro j
    simp only [mul_assoc,← Finset.mul_sum,hq.tangent,mul_zero]

variable [Algebra ℂ A]

theorem Horizontal.closed {F : Equation N A} {q : Pair N A} (hq : Horizontal F.form q)
    (j : Fin N) : divergence2 q j = 0 := by
  obtain ⟨P,rfl,_⟩ := F.represent q hq
  exact divergence2_contraction F.form P j

theorem horizontal_quotient (F : Equation N A) (hN : 0 < N) (T : TripleForm N A)
    (ht : Readout F.form T) (B : Pair N A)
    (hB : ∀ a b, gradientContract3 F.form T a b = F.form * B a b) :
    Horizontal F.form B := by
  constructor
  · intro i j
    apply F.mul_injective hN
    dsimp only
    rw [mul_neg,← hB,← hB]
    simp only [gradientContract3,ht.alt.last _ i j,mul_neg,Finset.sum_neg_distrib]
  · intro i j
    apply F.degree_of_mul hN
    rw [← hB]
    exact IsHomogeneous.sum _ _ _ fun a _ => F.homogeneous.pderiv.mul (ht.degree a i j)
  · intro j
    have hh := grad_grad F.form T ht.alt j
    simp only [hB,mul_assoc,← Finset.mul_sum] at hh
    apply F.mul_injective hN
    dsimp only
    rw [hh,mul_zero]

theorem horizontal_divergence (F : Equation N A) (hN : 0 < N) (T : TripleForm N A)
    (ht : Readout F.form T) : Horizontal F.form (divergence3 T) := by
  choose B hB using ht.tangent
  have hb := horizontal_quotient F hN T ht B hB
  constructor
  · intro i j
    simp only [divergence3,ht.alt.last _ i j,map_neg,Finset.sum_neg_distrib]
  · intro i j
    exact IsHomogeneous.sum _ _ _ fun a _ => (ht.degree a i j).pderiv
  · intro j
    have hh := div_grad F.form T ht.alt j
    have hzero : divergence2 (gradientContract3 F.form T) j = 0 := by
      calc
        _ = (∑ i, B i j * pderiv i F.form) + F.form * divergence2 B j := by
          simp [divergence2,hB,Finset.sum_add_distrib,Finset.mul_sum,add_comm]
        _ = 0 := by rw [hb.tangent,hb.closed,mul_zero,zero_add]
    exact neg_eq_zero.mp (hh.symm.trans hzero)

theorem n_sub_three_unit (hN : 5 ≤ N) : IsUnit ((N : A)-3) := by
  have he : ((N-3 : ℕ) : A) = (N : A) - 3 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  rw [← he]
  exact nat_unit _ (by omega)

theorem Equation.readout_exists (F : Equation N A) (hN : 5 ≤ N)
    (T : TripleForm N A) (ht : Readout F.form T) :
    ∃ P : Exterior N A, ∀ i j k, F.form ∣ T i j k - eulerWedge2 (F.contract P) i j k := by
  choose Q hQ using ht.wedge
  choose B hB using ht.tangent
  have hh : Horizontal F.form (divergence3 T - B) :=
    (horizontal_divergence F (by omega) T ht).sub (horizontal_quotient F (by omega) T ht B hB)
  obtain ⟨c,hc⟩ := (n_sub_three_unit (A := A) hN).exists_left_inv
  have hc' : C c * ((N : Form N A)-3) = 1 := by
    simpa only [map_mul,map_sub,map_natCast,map_ofNat,map_one] using
      congrArg (C (σ := Fin N)) hc
  obtain ⟨P,hP,_⟩ := F.represent _ (hh.mul c)
  refine ⟨P,fun i j k => ⟨C c * divergence4 Q i j k,?_⟩⟩
  rw [hP]
  have he := euler_congruence F (by omega) T ht.alt ht.degree Q B hQ hB i j k
  simp only [eulerWedge2] at he ⊢
  linear_combination C c * he - T i j k * hc'

end NcCubic.Paper.Family
