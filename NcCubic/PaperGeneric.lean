/- A-v66, Corollary pg-generic. -/
module
public import NcCubic.GenericFixed
public import NcCubic.GenericOpen
public import NcCubic.Geometry.CanonicalHypersurface

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial AlgebraicGeometry CategoryTheory Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
open Generic (Rank grassmann rankPoints)
open Family (Coeff ofCoeffs)
open JacobiEquations (parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra Family.coeffFintype
set_option maxHeartbeats 900000

/-- The rank-two projective variety is given by its homogeneous
vanishing ideal in the actual exterior-cube coordinates. The second
clause uses a dense principal open of the *full* space of cubic forms. -/
def GenericStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
  (IsIntegral (Join.scheme (grassmann (n+2))) ∧
    IsClosedImmersion (Join.inclusion (grassmann (n+2))) ∧
    (∀ (K : Type) [Field K] [Algebra ℂ K] (x : Fermat.Param (n+2) →ₐ[ℂ] K),
      (grassmann (n+2)).toIdeal ≤ RingHom.ker x.toRingHom ↔
        ∃ v : Fermat.Frame (n+2) K,
          parametersEquiv (n+2) ℂ K x = exteriorPower.ιMulti K 3 v) ∧
    ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
      [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
      (F : CubicPolynomial (n+2)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
      (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
        (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
      (hN : 5 ≤ n+2),
      vanishingIdeal ℂ (rankPoints ι hN F hne hF hi) = (grassmann (n+2)).toIdeal ∧
      ∀ x : ⋀[ℂ]^3 (CoordinateSpace (n+2)), x ≠ 0 →
        let π := hypersurfaceExteriorBivectorEquiv ι hN F hne hF hi x
        (BivectorSatisfiesJacobi _ π ∧ Rank ι F hF hi π 2 ↔
          ∃ v : Fin 3 → CoordinateSpace (n+2), x = exteriorPower.ιMulti ℂ 3 v)) ∧
  CubicLocus.Generically 0 (fun c : Coeff (n+2) → ℂ =>
    let F := ofCoeffs c
    let hF := Family.ofCoeffs_homogeneous c
    F ≠ 0 ∧ Smooth (CanonicalHypersurface.embedding F hF ≫ projToSpecCoeff ℂ (n+1)) ∧
    ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
      (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
        (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
      (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))),
      π ≠ 0 → BivectorSatisfiesJacobi _ π → Rank ι F hF hi π 2)

theorem generic : GenericStatement := by
  intro n hn
  refine ⟨⟨Generic.integral (by omega),inferInstance,fun _ _ _ => Generic.field_points,?_⟩,?_⟩
  · intro Z ι _ _ F hne hF hi hN
    exact ⟨Generic.fixed_ideal ι hN F hne hF hi, Generic.rank_two_iff ι hN F hne hF hi⟩
  · apply (Generic.general (show 0 < n+2 by omega)).mono
    rintro c _ _ ⟨hne,hg,hk⟩
    let hF := Family.ofCoeffs_homogeneous c
    refine ⟨hne,(CanonicalHypersurface.smooth_iff_isolated_gradient _ hF hne).mpr hg,?_⟩
    intro Z ι _ hi π hπ hj
    have hs := (ChartComparison.scheme_smooth_iff_isolated_gradient ι _ hF hne hi).mpr hg
    obtain ⟨D,hD⟩ := (normal (n+1) (by omega) Z ι _ hne hF hi).1 π hπ hj
    simpa only [hk D,Nat.mul_one] using Generic.of_display ι _ hF hi hD

end NcCubic.Paper
