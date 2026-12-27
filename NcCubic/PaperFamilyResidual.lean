/- A-v66, rem:pg-zero-restriction-leaf. In the case of one block whose
restriction vanishes, smoothness of the cubic suffices for the explicit
description by residual quadric surfaces. -/
module
public import NcCubic.PaperFamilyResidualGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial BlockRank JacobianBlocks AlgebraicGeometry CategoryTheory
open Geometry.CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the original coordinates, including the comparison of brackets and
the actual analytic leaves of the projective cubic. -/
theorem zero_restriction_leaf (n m : ℕ) (hN : 5 ≤ n+2) (he : n+2 = 3*1+(m+1))
    (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3) (hne : F ≠ 0)
    (hs : Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)))
    (P : Trivector (n+2)) (b : Module.Basis (BlockIndex 1 (m+1)) ℂ (CoordinateSpace (n+2)))
    (f : Potentials 1 (m+1)) (hf : ∀ s, (f s).IsHomogeneous 3) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) (hz : PlaneGradient.restrict (f 0) = 0) :
    (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g q) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis q b)) ∧
    Integrals.Leaves n hsum hf ∧ Residual.General hsum := by
  obtain ⟨hcov,hl⟩ := integrals n 0 (m+1) hN he F hF hne hs P b f hf hP hsum
  have hi := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨hcov,hl,Residual.general (he ▸ hN) (BlockHessian.homogeneous_in_basis hF b)
    (basis_prime (by omega) hF hi b) (basis_partials_ne hF hi b)
    ((PlaneGradient.isolated_in_basis_iff F b).mpr hi) hl hz⟩

end NcCubic.Paper
