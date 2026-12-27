/- Statement on geometric rank. All smooth realizations of a cubic
with the prescribed homogeneous ideal are covered. -/
module
public import NcCubic.PaperStackRelativeGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Supports
open AlgebraicGeometry StackQuotient Relative MvPolynomial CategoryTheory Geometry JacobiEquations
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {n : ℕ} {C : BigFppfSite.{0}} (a : Supports C (Nat.succ_pos n)) (h : 5 ≤ n+1)

def Ranks : Prop :=
  ∀ {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (P : Exterior (n+1) ℂ) (i : Relative.Index (n+1)),
    let π := hypersurfaceExteriorBivectorEquiv ι h F hne hF hi P
    (∃ x : total (n+1), x.val = point F P ∧ a.project x ∈ a.stackStratum i) ↔
      P ≠ 0 ∧ BivectorSatisfiesJacobi (ι ≫ projToSpecCoeff ℂ n) π ∧
      Generic.Rank ι F hF hi π (2 * count i)

theorem ranks : a.Ranks h := by
  intro Z ι _ _ F hne hF hi P i
  exact rank_iff ι h F hne hF hi a P i

end NcCubic.Paper.RelativePGL.Supports
