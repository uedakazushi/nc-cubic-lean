/- Canonical identification of the positive Euler middle term. -/
module
public import NcCubic.Geometry.CanonicalDataRatioAction
public import NcCubic.Geometry.BufferedQuadraticLift
@[expose] public noncomputable section
namespace NcCubic.Paper.Euler
open Geometry Geometry.QuadraticEulerLift AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjTwistRank
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem existsComparison (n : ℕ) :
    ∃ e : SheafExteriorFrame.sum (X := CanonicalTwistDuality.projective ℂ n)
      (twistObj ℂ n 1) (n+1) ≅ negativeEulerDual n,
      HasCanonicalRatioAction (e.hom ≫ eulerTangentMap ℂ n) :=
  ⟨_, CanonicalEulerMiddle.literalData_hasCanonicalRatioAction n⟩

end NcCubic.Paper.Euler
