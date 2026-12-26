/- A-v66, Example pg-reducible-hessian-no-rank-four. -/
module
public import NcCubic.HessianRanks
public import NcCubic.HessianReducible

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
open CanonicalHypersurface HessianExample
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Reducibility is witnessed on the underlying topological space of the
actual projective Hessian. We quantify over all presentations of the cubic
fourfold with the given equation. -/
def ReducibleStatement : Prop :=
  form = X 0 ^ 3 + X 1 ^ 3 + rename (Fin.natAdd 2) tail ∧
  Smooth (embedding tail tail_homogeneous ≫ projToSpecCoeff ℂ 3) ∧
  Smooth (embedding form homogeneous ≫ projToSpecCoeff ℂ 5) ∧
  polynomialMatrix = (6:R) • scaled ∧
  polynomialMatrix.det = 6^6 * (X 0 * (X 1 * last.det)) ∧
  (∀ a b, eval (sample a b) last.det = -15) ∧
  polynomialMatrix.det ≠ 0 ∧
  ¬ PreirreducibleSpace (scheme polynomialMatrix.det homogeneous_det) ∧
  HessianProjector.Algebra form = {T | ∃ a b c, T = diag a b c} ∧
  {r : ℕ | ∃ T ∈ HessianProjector.Algebra form, T*T = T ∧ T.rank = r} =
    {0,1,2,4,5,6} ∧
  ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {form})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5)), BivectorSatisfiesJacobi _ π →
      ¬Generic.Rank ι form homogeneous hi π 4

theorem reducible : ReducibleStatement := by
  refine ⟨explicit, ?_, ?_, normalized, determinant, eval_last, det_ne,
    HessianExample.reducible, symmetrizers, ranks, fun _ ι _ _ => no_rank_four ι⟩
  · exact (smooth_iff_isolated_gradient (n := 2) _ _
      (polynomial_ne_zero_of_isolated_gradient (by decide) tail_isolated)).mpr tail_isolated
  · exact (smooth_iff_isolated_gradient (n := 4) _ _
      (polynomial_ne_zero_of_isolated_gradient (by decide) isolated)).mpr isolated

end NcCubic.Paper
