/- Idempotent ranks and the nonexistence of a rank-four Poisson
structure for the example. -/
module
public import NcCubic.HessianSymmetrizer
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianExample
open Matrix MvPolynomial
open HessianProjector (rank_four)

open scoped Classical in
theorem rank_diag (a b c : ℂ) :
    (diag a b c).rank = (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) +
      (if c = 0 then 0 else 4) := by
  rw [diag,rank_diagonal,Fintype.card_subtype,Finset.card_filter]
  simp [Fin.sum_univ_succ,values,show (2:Fin 6) ≠ 1 by decide,
    show (3:Fin 6) ≠ 1 by decide,
    show (4:Fin 6) ≠ 1 by decide,show (5:Fin 6) ≠ 1 by decide]
  split_ifs <;> decide

theorem idempotent (a b c : ℂ) (ha : a*a = a) (hb : b*b = b) (hc : c*c = c) :
    diag a b c * diag a b c = diag a b c := by
  rw [diag, diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [values]
  split_ifs <;> assumption

theorem realizes (a b c : ℂ) (ha : a*a = a) (hb : b*b = b) (hc : c*c = c) {r : ℕ}
    (hr : (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) +
      (if c = 0 then 0 else 4) = r) :
    ∃ T ∈ HessianProjector.Algebra form, T*T = T ∧ T.rank = r :=
  ⟨diag a b c,by rw [symmetrizers]; exact ⟨a,b,c,rfl⟩,idempotent a b c ha hb hc,
    (rank_diag a b c).trans hr⟩

theorem ranks :
    {r : ℕ | ∃ T ∈ HessianProjector.Algebra form, T*T = T ∧ T.rank = r} =
      {0,1,2,4,5,6} := by
  ext r
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨T,h,_,rfl⟩
    rw [symmetrizers] at h
    obtain ⟨a,b,c,rfl⟩ := h
    rw [rank_diag]
    split_ifs <;> omega
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact realizes 0 0 0 (by simp) (by simp) (by simp) (by simp)
    · exact realizes 1 0 0 (by simp) (by simp) (by simp) (by simp)
    · exact realizes 1 1 0 (by simp) (by simp) (by simp) (by simp)
    · exact realizes 0 0 1 (by simp) (by simp) (by simp) (by simp)
    · exact realizes 1 0 1 (by simp) (by simp) (by simp) (by simp)
    · exact realizes 1 1 1 (by simp) (by simp) (by simp) (by simp)

open AlgebraicGeometry CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem no_rank_four {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {form})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5)) (hj : BivectorSatisfiesJacobi _ π) :
    ¬Generic.Rank ι form homogeneous hi π 4 := by
  intro hr
  have he : 3 ∈ {r : ℕ | ∃ T ∈ HessianProjector.Algebra form, T*T = T ∧ T.rank = r} :=
    rank_four ι (polynomial_ne_zero_of_isolated_gradient (by decide) isolated) homogeneous hi π hj hr
  rw [ranks] at he
  simp at he

end NcCubic.Paper.HessianExample
