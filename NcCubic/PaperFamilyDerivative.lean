/- Transport of one summand of the Schouten bracket, before cyclic
summation. -/
module
public import NcCubic.PaperFamilyContraction
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

def derivative (q : Pair N A) (i : Fin N) : Form N A →ₗ[A] Form N A :=
  ∑ a, q i a • (pderiv a).toLinearMap

theorem derivative_apply (q : Pair N A) (i : Fin N) (F : Form N A) :
    derivative q i F = ∑ l, q i l * pderiv l F := by
  simp only [derivative,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem derivative_C_mul (q : Pair N A) (i : Fin N) (r : A) (F : Form N A) :
    derivative q i (C r * F) = C r * derivative q i F := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]

theorem derivative_transform (g : GLN N A) (q : Pair N A) (i : Fin N) (F : Form N A) :
    derivative (bivectorTransform g q) i (transform g F) =
      ∑ a, C (g.val i a) * transform g (derivative q a F) := by
  simp only [derivative_apply,bivectorTransform,Finset.sum_mul,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul (transform g),← transform_gradient,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  ring

def threeTransform (g : GLN N A) (q : Array3 N (Form N A)) (i j k : Fin N) : Form N A :=
  ∑ a, ∑ b, ∑ c, C (g.val i a * g.val j b * g.val k c) * transform g (q a b c)

def leg (q r : Pair N A) (i j k : Fin N) : Form N A := derivative q i (r j k)

theorem leg_transform (g : GLN N A) (q r : Pair N A) (i j k : Fin N) :
    leg (bivectorTransform g q) (bivectorTransform g r) i j k =
      threeTransform g (leg q r) i j k := by
  have he : bivectorTransform g r j k =
      transform g (∑ b, ∑ c, C (g.val j b * g.val k c) * r b c) := by
    simp only [bivectorTransform,map_sum,map_mul (transform g),transform_C]
  rw [leg,he,derivative_transform]
  simp only [threeTransform,leg,map_sum,derivative_C_mul,map_mul (transform g),transform_C,
    Finset.mul_sum,mul_assoc,map_mul]

theorem threeTransform_cycle (g : GLN N A) (q : Array3 N (Form N A)) (i j k : Fin N) :
    threeTransform g q j k i = threeTransform g (fun a b c => q b c a) i j k := by
  unfold threeTransform
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (g.val j b * g.val k c),mul_assoc]

end NcCubic.Paper.Family
