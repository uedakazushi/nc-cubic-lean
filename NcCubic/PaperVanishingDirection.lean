/- Algebraic differentiation of polynomials in tangent directions. -/
module

public import NcCubic.PaperVanishingMinor
public import NcCubic.PaperVanishingReduced

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} {Z : Variety r n}

def D (v : Vec r) : Derivation ℂ (S r) (S r) :=
  ∑ i, (C (v i) : S r) • (pderiv i : Derivation ℂ (S r) (S r))

theorem D_apply (v : Vec r) (f : S r) :
    D v f = ∑ i, C (v i) * pderiv i f := by
  simp [D,sum_apply]

@[simp] theorem D_C (v : Vec r) (c : ℂ) : D v (C c) = 0 :=
  (D v).map_algebraMap c

@[simp] theorem D_X (v : Vec r) (i : Idx r) : D v (X i) = C (v i) := by
  simp [D_apply,pderiv_X,Pi.single_apply]

theorem D_tangent (x : Z.Point) {v : Vec r} (hv : v ∈ tangent x) (f : S r)
    (hf : ∀ y : Z.Point, eval y.coord f = 0) : eval x.coord (D v f) = 0 := by
  have hm := Z.detect hf
  rw [← Z.presentation.ideal] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    rw [D_apply,map_sum]
    simpa [grad,jac,Matrix.mulVec,dotProduct,mul_comm] using
      congrFun ((mem_tangent x).mp hv) i
  | zero => simp
  | add _ _ _ _ ih jh =>
    rw [map_add,map_add,ih,jh,add_zero]
  | smul a g hg ih =>
    have hz : ∀ y : Z.Point, eval y.coord g = 0 :=
      fun y => y.vanish (by rw [← Z.presentation.ideal]; exact hg)
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,ih,hz x,mul_zero,zero_mul,zero_add]

theorem D_comm (v w : Vec r) (f : S r) : D v (D w f) = D w (D v f) := by
  simp only [D_apply,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm,mul_left_comm]

theorem D_prod {ι : Type} [DecidableEq ι] (v : Vec r) (s : Finset ι) (f : ι → S r) :
    D v (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D v (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,
      Finset.sum_insert hi,Finset.prod_insert hi,ite_eq_left rfl,add_comm,Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact (ite_eq_right (ne_of_mem_of_not_mem hj hi)).symm
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_insert hi,ite_eq_right (ne_of_mem_of_not_mem hj hi).symm]

end NcCubic.Paper.LowTwist.Variety
