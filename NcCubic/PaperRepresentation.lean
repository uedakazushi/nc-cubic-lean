/- The full representation and extension statement, A-v66, prop:pg-represent. -/
module
public import NcCubic.Geometry.GeometricRepresentationEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Extension means equality in the actual pullback of the ambient exterior
square, using the adjunction unit and the exterior differential of the
immersion. The transport changes only the spelling of the structure map. -/
def Extends {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n)
    (τ : AlgebraicBivector (CotangentCoordinates.ambientProjection n))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) : Prop :=
  BivectorExtends ι (CotangentCoordinates.ambientProjection n)
    (CotangentCoordinates.projectiveCotangent_locallyFreeOfRank n).isFiniteLocallyFree
    τ (toNativeBivector ι π)

/-- No Jacobi or smoothness assumption is needed for this extension step. -/
theorem existsUnique_extension {n : ℕ} {Z : Scheme}
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) :
    ∃! τ, Extends ι τ π :=
  CubicAmbientLift.existsUnique_lift (by omega) ι ⟨F,hF⟩ hF0 hideal (toNativeBivector ι π)

/-- For fixed F, the exterior-cube isomorphism has the projectivized gradient
contraction as its operation on every open. Every bivector, including zero,
has a unique global ambient extension. -/
def RepresentStatement : Prop :=
  ∀ (n : ℕ), 5 ≤ n+1 → ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient n)
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (F : CubicPolynomial (n+1)) (_hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F}),
    (∃ e : (⋀[ℂ]^3 (CoordinateSpace (n+1))) ≃ₗ[ℂ]
      bivectorCoefficientSections (ι ≫ projToSpecCoeff ℂ n),
      ∀ P, HasStandardRepresentative ι F hF hideal (e P) (exteriorTrivectorEquiv (n+1) P)) ∧
    (∀ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n), ∃! τ, Extends ι τ π)

theorem represent : RepresentStatement := by
  intro n hN Z ι _ _ F hF0 hF hideal
  exact ⟨⟨hypersurfaceExteriorBivectorEquiv ι hN F hF0 hF hideal,
      hypersurfaceExteriorBivectorEquiv_standardRepresentative ι hN F hF0 hF hideal⟩,
    existsUnique_extension ι hN F hF0 hF hideal⟩

end NcCubic.Paper
