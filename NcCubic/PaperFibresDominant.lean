/- Supplement to A-v66, prop:pg-first-integrals. Every general value of
either weighted base admits a maximal-rank representative and hence a
symplectic leaf. No condition on the individual plane sections is needed. -/
module
public import NcCubic.PaperFibresDominantLeaves

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

def FibresDominantStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3), HasBlockTrivector P b →
    ∀ hsum : polynomialInBasis F b = ∑ s, part f s,
    (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g h) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis h b)) ∧
    Integrals.Leaves n hsum hf ∧ Fibres.Dominant.Images hsum hf

theorem fibresDominant : FibresDominantStatement := by
  intro n k m hN he F hF hne hs P b f hf hP hsum
  obtain ⟨hc,hl⟩ := integrals n k m hN he F hF hne hs P b f hf hP hsum
  have hi := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨hc,hl,Fibres.Dominant.images (BlockHessian.homogeneous_in_basis hF b)
    ((PlaneGradient.isolated_in_basis_iff F b).mpr hi) hl⟩

end NcCubic.Paper
