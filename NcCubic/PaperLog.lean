/- A-v66, prop:pg-log. The number of blocks is written k+1 so that
the omitted final block is specified even when there is just one. -/
module
public import NcCubic.PaperLogSections

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The bracket and the cone formulas use the same basis as both
global sections. No smoothness condition on the individual plane cubics
is needed. The restricted form can have degree zero. -/
def LogStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (hf : ∀ j, (f j).IsHomogeneous 3), HasBlockTrivector P b →
      polynomialInBasis F b = ∑ j, part f j →
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    Log.Display (polynomialInBasis F b) f ∧
    m+k-1 = n-2*(k+1) ∧
    Log.Sections.Realization (BlockHessian.homogeneous_in_basis hF b) hf

theorem log : LogStatement := by
  intro n k m hN he F hF hne hs P b f hf hP hsum
  have hc := normalForm_bracket_covariance F P b f hP hsum
  have hd := Log.display (he ▸ hN) hf hsum ((PlaneGradient.isolated_in_basis_iff F b).mpr
    ((smooth_iff_isolated_gradient F hF hne).mp hs))
  have hi := (fibres n k m hN he F hF hne hs P b f hf hP hsum).2
  exact ⟨hc,hd,by omega,Log.Sections.realize _ hf hsum hi⟩

end NcCubic.Paper
