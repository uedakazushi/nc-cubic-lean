/- The locally closed pieces on the stack detect the generic Poisson
rank on a smooth cubic, for every realization of the equation. -/
module
public import NcCubic.PaperStackRelativePoints
public import NcCubic.PaperRelativeRank

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeStack
open StackQuotient Relative
open MvPolynomial CategoryTheory AlgebraicGeometry Geometry JacobiEquations
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    {C : BigFppfSite.{0}} (H : Suitable C (RelativeScheme.pairPresentation (Nat.succ_pos n)))
local notation "g" => ι ≫ projToSpecCoeff ℂ n
local notation "realize" => hypersurfaceExteriorBivectorEquiv ι hN F hne hF hi


theorem rank_iff (P : Exterior (n+1) ℂ) (i : Relative.Index (n+1)) :
    (∃ x : total (n+1), x.val = point F P ∧
      toStack _ H x ∈ rankPiece _ H i) ↔ P ≠ 0 ∧
      BivectorSatisfiesJacobi g (realize P) ∧ Generic.Rank ι F hF hi (realize P) (2 * count i) := by
  rw [← point_stratum_iff_rank ι hN F hne hF hi P i, ← image_piece i,
    ← (stratum (Nat.succ_pos n) H (by omega) i).2.2.1]
  exact ⟨by rintro ⟨x,h,h'⟩; exact ⟨x,h',h⟩,by rintro ⟨x,h,h'⟩; exact ⟨x,h',h⟩⟩

end NcCubic.Paper.RelativeStack
