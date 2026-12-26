/- Alternating arrays and genuine exterior-cube tensors over general
bases. -/
module
public import NcCubic.PaperFamilyTensor
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open Geometry.KoszulCoordinates JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

structure Alternating (q : Array3 N A) : Prop where
  first : ∀ i j k, q j i k = -q i j k
  last : ∀ i j k, q i k j = -q i j k

theorem Alternating.cycle {q : Array3 N A} (hq : Alternating q) (i j k : Fin N) :
    q j k i = q i j k := by
  rw [hq.last j i k,hq.first i j k,neg_neg]

theorem Alternating.reverse {q : Array3 N A} (hq : Alternating q) (i j k : Fin N) :
    q k j i = -q i j k := by
  rw [hq.first j k i,hq.cycle]

theorem ordered_alternating (P : Exterior N A) : Alternating (ordered P) := by
  have hp : P ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 3
      (M := Fin N → A))) := by rw [exteriorPower.ιMulti_span]; trivial
  induction hp using Submodule.span_induction with
  | mem P h =>
    obtain ⟨v,rfl⟩ := h
    have h₂ (i j k : Fin N) : ![i,j,k] 2 = k := rfl
    constructor <;> intro i j k <;>
      simp only [ordered,coefficient_ιMulti,Matrix.det_fin_three,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,h₂] <;> ring
  | zero => constructor <;> simp [ordered]
  | add P Q _ _ hP hQ =>
    have he (i j k) : ordered (P+Q) i j k = ordered P i j k + ordered Q i j k :=
      map_add _ _ _
    constructor
    · intro i j k
      rw [he,he,hP.first i j k,hQ.first i j k,neg_add]
    · intro i j k
      rw [he,he,hP.last i j k,hQ.last i j k,neg_add]
  | smul r P _ hP =>
    rw [ordered_smul]
    constructor
    · intro i j k
      rw [hP.first i j k,mul_neg]
    · intro i j k
      rw [hP.last i j k,mul_neg]

def unsigned (q : Array3 N A) : Exterior N A :=
  ∑ a, ∑ b, ∑ c, q a b c • exteriorPower.ιMulti A 3 ![basisVector a,basisVector b,basisVector c]

theorem ordered_unsigned (q : Array3 N A) (i j k : Fin N) :
    ordered (unsigned q) i j k =
      q i j k - q i k j - q j i k + q j k i + q k i j - q k j i := by
  have h₂ (a b c : Fin N) : ![a,b,c] 2 = c := rfl
  have h₃ (a b c : Fin N → A) : ![a,b,c] 2 = c := rfl
  simp only [unsigned,ordered,map_sum,map_smul,smul_eq_mul,coefficient_ιMulti,
    Matrix.det_fin_three,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,h₂,h₃,
    mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hm (i j k : Fin N) :
      ∑ a, ∑ b, ∑ c, q a b c * (basisVector a i * basisVector b j * basisVector c k) = q i j k := by
    simp [basisVector,Pi.single_apply,mul_ite]
  simp only [hm]

theorem ordered_six {q : Array3 N A} (h : Alternating q) (i j k : Fin N) :
    ordered (unsigned q) i j k = 6 * q i j k := by
  rw [ordered_unsigned,h.last i j k,h.first i j k,h.reverse i j k,h.cycle i j k,
    h.cycle j k i,h.cycle i j k]
  ring

theorem exists_tensor [Algebra ℂ A] {q : Array3 N A} (h : Alternating q) :
    ∃ P : Exterior N A, ordered P = q := by
  let r := algebraMap ℂ A (6:ℂ)⁻¹
  have hr : r * 6 = 1 := by
    simpa only [r,map_mul,map_ofNat,map_one] using congrArg (algebraMap ℂ A) (inv_mul_cancel₀ (by norm_num : (6:ℂ) ≠ 0))
  refine ⟨r • unsigned q,?_⟩
  funext i j k
  simp only [ordered_smul,ordered_six h,← mul_assoc,hr,one_mul]

end NcCubic.Paper.Family
