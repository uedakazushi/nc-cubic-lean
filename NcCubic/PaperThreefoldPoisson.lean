/- Realization of the Fermat tensor by a nonzero Poisson section on
the smooth projective cubic, with the determinant bracket in block coordinates. -/
module
public import NcCubic.PaperThreefoldEquation
public import NcCubic.PaperJacobi
public import NcCubic.Geometry.HypersurfaceBivectorLinear

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open AlgebraicGeometry CategoryTheory Geometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
open Geometry.CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev X₀ := scheme equation degree
abbrev j : X₀ ⟶ ProjectiveAmbient 4 := embedding equation degree
abbrev structureMap := j ≫ projToSpecCoeff ℂ 4
local instance smoothThreefold : Smooth (j ≫ projToSpecCoeff ℂ 4) := smooth

theorem ideal_eq : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
    (homogeneousSubmodule (Fin 5) ℂ) j = Ideal.span {equation} :=
  idealOfClosedSubscheme_embedding equation degree 0 1 Fin.zero_ne_one

def bivector : AlgebraicBivector structureMap :=
  hypersurfaceBivector j equation tensor degree ideal_eq

theorem poisson : bivector ≠ 0 ∧ BivectorSatisfiesJacobi structureMap bivector ∧
    HasStandardRepresentative j equation degree ideal_eq bivector tensor := by
  have hs := hypersurfaceBivector_standardRepresentative j equation tensor degree ideal_eq
  refine ⟨?_,(jacobi_iff_polynomial_of_standard j (by decide) equation equation_ne degree
    ideal_eq bivector tensor hs).mpr jacobi,hs⟩
  intro h
  apply blockTrivector_ne_zero tensor (by decide : 1 ≤ 1) basis block
  apply hypersurfaceBivectorLinear_injective j equation degree ideal_eq (by decide) equation_ne
  exact h.trans (hypersurfaceBivector_zero j equation degree ideal_eq).symm

theorem covariance (a b : CubicPolynomial 5) :
    polynomialInBasis (bracketFromCoefficients (contractionCoefficients equation tensor) a b)
      basis = JacobianBlocks.blockBracket potentials (polynomialInBasis a basis)
        (polynomialInBasis b basis) :=
  normalForm_bracket_covariance equation tensor basis potentials block in_basis a b

end NcCubic.Paper.Threefold
