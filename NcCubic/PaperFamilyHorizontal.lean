/- Representation by horizontal quadratic coefficients over every
commutative complex algebra. -/
module
public import NcCubic.PaperFamilyAlternating
public import NcCubic.PaperFamilySyzygy
public import NcCubic.PaperFamilyContraction
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations

variable {N : ℕ} {A : Type*} [CommRing A]

theorem nat_unit [Algebra ℂ A] (d : ℕ) (hd : d ≠ 0) : IsUnit (d : A) := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ A)

theorem two_cancel [Algebra ℂ A] {x : A} (h : x = -x) : x = 0 := by
  apply (nat_unit (A := A) 2 (by decide)).mul_right_cancel
  rw [zero_mul,Nat.cast_ofNat,mul_two]
  exact eq_neg_iff_add_eq_zero.mp h

theorem sum_skew [Algebra ℂ A] {ι : Type*} [Fintype ι] (f : ι → ι → A)
    (hf : ∀ i j, f j i = -f i j) : ∑ i, ∑ j, f i j = 0 := by
  apply two_cancel
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hf _ _

structure Horizontal (F : Form N A) (q : Pair N A) : Prop where
  skew : ∀ i j, q j i = -q i j
  degree : ∀ i j, (q i j).IsHomogeneous 2
  tangent : ∀ j, ∑ i, q i j * pderiv i F = 0

namespace Equation
variable (F : Equation N A)

def contract (P : Exterior N A) : Pair N A := contraction F.form (ordered P)

theorem contract_injective : Function.Injective F.contract := by
  intro P Q h
  apply ordered_injective
  funext i j k
  exact congrFun (F.gradient_unique (ordered P i j) (ordered Q i j)
    (congrFun (congrFun h i) j)) k

theorem contract_horizontal [Algebra ℂ A] (P : Exterior N A) : Horizontal F.form (F.contract P) := by
  have hp := ordered_alternating P
  constructor
  · intro i j
    simp only [contract,contraction,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hp.first i j a,map_neg,neg_mul]
  · intro i j
    exact IsHomogeneous.sum _ _ _ (fun a _ => F.homogeneous.pderiv.C_mul _)
  · intro j
    simp only [contract,contraction,Finset.sum_mul]
    apply sum_skew
    intro i a
    rw [hp.reverse i j a,map_neg,neg_mul,neg_mul,mul_right_comm]

theorem represent [Algebra ℂ A] (q : Pair N A) (hq : Horizontal F.form q) :
    ∃! P : Exterior N A, F.contract P = q := by
  choose w hw using fun j => F.quadratic_syzygy (fun i => q i j)
    (fun i => hq.degree i j) (hq.tangent j)
  let z : Array3 N A := fun i j a => w j a i - w j i a
  have hz (i j : Fin N) : ∑ a, C (z i j a) * pderiv a F.form = q i j := congrFun (hw j) i
  have h₁ (i j a : Fin N) : z j i a = -z i j a := by
    suffices z j i = fun a => -z i j a from congrFun this a
    apply F.gradient_unique
    simp only [hz,hq.skew i j,map_neg,neg_mul,Finset.sum_neg_distrib]
  have h₂ (i j a : Fin N) : z a j i = -z i j a := (neg_sub _ _).symm
  have ha : Alternating z := ⟨h₁,fun i j a => by
    rw [h₁ a i j,h₂ j i a,h₁ i j a,neg_neg]⟩
  obtain ⟨P,hP⟩ := exists_tensor ha
  have he : F.contract P = q := by
    rw [contract,hP]
    exact funext fun i => funext fun j => hz i j
  exact ⟨P,he,fun _ h => F.contract_injective (h.trans he.symm)⟩

end Equation
end NcCubic.Paper.Family
