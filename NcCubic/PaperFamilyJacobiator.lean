/- Copyright (c) 2026 nc-cubic contributors. All rights reserved.
Generalization of the Jacobiator identities in Divergence to arbitrary commutative complex algebras. -/
module
public import NcCubic.PaperFamilyOperators
public import NcCubic.Geometry.HomogeneousDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

/-- A divergence-free bivector has divergence-free Jacobiator. -/
theorem divergence3_cyclic [Algebra ℂ A]
    (q : Fin N → Fin N → Form N A)
    (hskew : ∀ i j, q j i = -q i j)
    (hdiv : ∀ j, divergence2 q j = 0) (i j : Fin N) :
    divergence3 (cyclic q q) i j = 0 := by
  have hd (j r) : ∑ a, pderiv a (pderiv r (q a j)) = 0 := by
    simp_rw [pderiv_comm]
    rw [← map_sum]
    change pderiv r (divergence2 q j) = 0
    rw [hdiv, map_zero]
  have hA : (∑ a, ∑ r, pderiv a (q a r) * pderiv r (q i j)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    change (∑ r, divergence2 q r * pderiv r (q i j)) = 0
    simp [hdiv]
  have hB : (∑ a, ∑ r, q a r * pderiv a (pderiv r (q i j))) = 0 := by
    apply two_cancel
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    rw [hskew, pderiv_comm]
    ring
  have hD : (∑ a, ∑ r, q i r * pderiv a (pderiv r (q j a))) = 0 := by
    rw [Finset.sum_comm]
    have hja (a) : q j a = -q a j := hskew a j
    simp only [hja, map_neg]
    simp only [← Finset.mul_sum]
    simp only [Finset.sum_neg_distrib, hd, neg_zero, mul_zero, Finset.sum_const_zero]
  have hF : (∑ a, ∑ r, q j r * pderiv a (pderiv r (q a i))) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hd, mul_zero, Finset.sum_const_zero]
  have hCE : (∑ a, ∑ r, pderiv a (q i r) * pderiv r (q j a)) +
      (∑ a, ∑ r, pderiv a (q j r) * pderiv r (q a i)) = 0 := by
    rw [← neg_eq_iff_add_eq_zero]
    rw [Finset.sum_comm (f := fun a r => pderiv a (q j r) * pderiv r (q a i))]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    rw [hskew i r, map_neg]
    ring
  simp only [divergence3, cyclic, map_sum, map_add, pderiv_mul,
    Finset.sum_add_distrib]
  linear_combination hA + hB + hD + hF + hCE

/-- The Jacobiator of a bracket with polynomial Casimir is horizontal for
that polynomial's differential. -/
theorem gradientContract3_cyclic (F : Form N A)
    (q : Fin N → Fin N → Form N A)
    (hskew : ∀ i j, q j i = -q i j)
    (hcasimir : ∀ j, ∑ a, q a j * pderiv a F = 0) (i j : Fin N) :
    gradientContract3 F (cyclic q q) i j = 0 := by
  have hd (r j) : (∑ a, pderiv a F * pderiv r (q a j)) =
      -(∑ a, q a j * pderiv r (pderiv a F)) := by
    have hh := congrArg (pderiv r) (hcasimir j)
    simp only [map_sum, pderiv_mul, Finset.sum_add_distrib, map_zero] at hh
    have hc : (∑ a, pderiv a F * pderiv r (q a j)) =
        ∑ a, pderiv r (q a j) * pderiv a F := by
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hc]
    exact eq_neg_of_add_eq_zero_left hh
  have hA : (∑ a, ∑ r, pderiv a F * (q a r * pderiv r (q i j))) = 0 := by
    rw [Finset.sum_comm]
    have hm (r) : (∑ a, pderiv a F * (q a r * pderiv r (q i j))) = 0 := by
      calc
        _ = (∑ a, q a r * pderiv a F) * pderiv r (q i j) := by
          simp only [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
        _ = 0 := by rw [hcasimir, zero_mul]
    simp [hm]
  have hB : (∑ a, ∑ r, pderiv a F * (q i r * pderiv r (q j a))) =
      ∑ r, ∑ a, q i r * q a j * pderiv r (pderiv a F) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have hja (a) : q j a = -q a j := hskew a j
    simp only [hja, map_neg]
    calc
      _ = -q i r * ∑ a, pderiv a F * pderiv r (q a j) := by
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by rw [hd]; simp only [neg_mul_neg, Finset.mul_sum];
                  apply Finset.sum_congr rfl; intro a _; ring
  have hC : (∑ a, ∑ r, pderiv a F * (q j r * pderiv r (q a i))) =
      -(∑ r, ∑ a, q j r * q a i * pderiv r (pderiv a F)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = q j r * ∑ a, pderiv a F * pderiv r (q a i) := by
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by rw [hd]; simp [Finset.mul_sum, mul_assoc]
  have hsym : (∑ r, ∑ a, q i r * q a j * pderiv r (pderiv a F)) =
      ∑ r, ∑ a, q j r * q a i * pderiv r (pderiv a F) := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro a _
    rw [hskew j a, hskew i r, pderiv_comm]
    ring
  simp only [gradientContract3, cyclic, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [hA, hB, hC, hsym]
  ring


end NcCubic.Paper.Family
