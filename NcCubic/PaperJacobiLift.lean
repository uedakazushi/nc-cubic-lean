/- The unique ambient extension itself is the projectivized contraction. -/
module
public import NcCubic.PaperJacobiExtraction
public import NcCubic.PaperEulerProjectivization
public import NcCubic.Geometry.GeometricConverse

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Geometry.CotangentCoordinates Geometry.NormalTangencyExtraction
open Geometry.ProjectiveCoordinateDerivatives
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000
variable {n : ℕ} {Z : Scheme}

private theorem ambient_bracket_reindex (τ : AlgebraicBivector (ambientProjection n))
    (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
    (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
      (algebraicBivectorBracket (X := CanonicalTwistDuality.projective ℂ n)
        (ambientProjection n) τ).bracket U a b := by
  have he : algebraicBivectorBracket (ambientProjection n) τ =
      algebraicBivectorBracket (X := CanonicalTwistDuality.projective ℂ n)
        (ambientProjection n) τ := rfl
  exact congrArg (fun D : StructureSheafBracket (ProjectiveAmbient n) => D.bracket U a b) he

/-- A genuine ambient extension admits a *horizontal* representative with
the right bracket on projective space, not just after restriction to X. -/
theorem exists_ambient_contraction
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hgrad : HasIsolatedGradientZero F)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (τ : AlgebraicBivector (ambientProjection n))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) (hτ : Extends ι τ π) :
    ∃ P : Trivector (n+1), ∀ (U : (ProjectiveAmbient n).Opens)
      (a b : Γ(ProjectiveAmbient n,U)),
      (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
        (contractionProjectiveBracket F P hF).bracket U a b := by
  obtain ⟨B,hB⟩ := Euler.projectivize_surjective n (by omega) τ
  let q := Euler.entry B
  let hd := Euler.entry_degree B
  let hs := Euler.entry_skew B
  have he (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
      (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
        (ambientProjectiveBracket q hd).bracket U a b :=
    (ambient_bracket_reindex τ U a b).trans
      ((algebraicBivectorBracket_congr_of_eq (X := CanonicalTwistDuality.projective ℂ n)
        (ambientProjection n) hB.symm U a b).trans (Euler.projectivize_bracket n B U a b))
  exact exists_ambient_contraction_of_quadratic ι F hF0 hF hgrad hideal τ π hτ q hd hs he

/-- The polynomial trivector just found is the given representative, by
injectivity on the hypersurface. This does not presuppose Jacobi. -/
theorem extension_bracket_of_standard
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (τ : AlgebraicBivector (ambientProjection n)) (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n))
    (hτ : Extends ι τ π) (P : Trivector (n+1)) (hP : HasStandardRepresentative ι F hF hideal π P)
    (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
    (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
      (contractionProjectiveBracket F P hF).bracket U a b := by
  have hgrad := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hF0 hideal
  obtain ⟨Q,hQ⟩ := exists_ambient_contraction ι hN F hF0 hF hgrad hideal τ π hτ
  have hrep := structureSheafBracket_eq_hypersurfaceGlobalBracket_of_pullback
    ι F hF hideal Q (algebraicBivectorBracket (ambientProjection n) τ)
    (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ n) π)
    (bracket_pullback_of_extension ι τ π hτ) hQ
  have hpq := trivector_eq_of_hypersurfaceGlobalBracket_eq ι hN F hF0 hF hgrad hideal P Q
    (fun W x y => (hP W x y).symm.trans (hrep W x y))
  subst Q
  exact hQ U a b

/-- Jacobi for a prescribed contraction survives its projectivization, now
as a statement about the actual ambient exterior-square section. -/
theorem extension_jacobi_of_polynomial
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (τ : AlgebraicBivector (ambientProjection n)) (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n))
    (hτ : Extends ι τ π) (P : Trivector (n+1)) (hP : HasStandardRepresentative ι F hF hideal π P)
    (hJ : SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P))) :
    BivectorSatisfiesJacobi (ambientProjection n) τ :=
  GeometricConverse.jacobi_of_bracket_eq_poisson (ambientProjection n) τ
    (contractionProjectivePoisson F P hF hJ)
    (extension_bracket_of_standard ι hN F hF0 hF hideal τ π hτ P hP)

end NcCubic.Paper
