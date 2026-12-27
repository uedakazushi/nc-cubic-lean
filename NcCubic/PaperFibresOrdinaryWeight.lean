/- Without weight-one variables every monomial of ordinary degree
d has weighted degree 3d. Both gradings have exactly the same
homogeneous ideals, even when the variable set is empty. -/
module
public import NcCubic.PaperFibresClosed
public import NcCubic.PaperFibresOrdinaryChange

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

abbrev ordinaryGrading := homogeneousSubmodule (Base k 0) ℂ
abbrev ordinaryScheme := AlgebraicGeometry.Proj (ordinaryGrading k)

theorem weight_three (i : Base k 0) : weight i = 3 := by
  rcases i with i | i
  · exact Fin.elim0 i
  · rfl

theorem degree_three (s : Base k 0 →₀ ℕ) :
    Finsupp.weight weight s = 3 * Finsupp.weight (1 : Base k 0 → ℕ) s := by
  simp only [Finsupp.weight_apply,Finsupp.sum,Finset.mul_sum,weight_three,Pi.one_apply,
    smul_eq_mul,one_mul,mul_comm]

def triple : Reindex (ordinaryGrading k) (grading k 0) where
  degree d := 3 * d
  zero := rfl
  positive _ hd := by omega
  mem {_ _} h := by
    intro s hs
    exact (degree_three k s).trans (congrArg (3 * ·) (h hs))

def divide : Reindex (grading k 0) (ordinaryGrading k) where
  degree d := (d + 2)/3
  zero := rfl
  positive _ hd := by omega
  mem {_ _} h := by
    intro s hs
    have e := h hs
    rw [degree_three] at e
    omega

theorem homogeneousCore_eq (I : Ideal (MvPolynomial (Base k 0) ℂ)) :
    (I.homogeneousCore (grading k 0)).toIdeal =
      (I.homogeneousCore (ordinaryGrading k)).toIdeal :=
  (divide k).core_eq (triple k) I

end NcCubic.Paper.Fibres.Weighted
