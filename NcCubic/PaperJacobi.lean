/- Schouten lifting and the Poisson property of the unique ambient extension,
A-v66, prop:pg-jacobi-extension. -/
module
public import NcCubic.PaperJacobiSheaf
public import NcCubic.PaperJacobiLift

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Geometry.CotangentCoordinates
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Schouten
variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- The Schouten bracket of actual bivector sections, evaluated as an
alternating triderivation on the structure sheaf. -/
def bivectors (π τ : AlgebraicBivector f) :=
  onOpens (algebraicBivectorBiderivation f π) (algebraicBivectorBiderivation f τ)

theorem bivectors_self_iff (π : AlgebraicBivector f) :
    bivectors f π π = 0 ↔ BivectorSatisfiesJacobi f π :=
  self_onOpens_eq_zero_iff (algebraicBivectorBiderivation f π) f

end Schouten

variable {n : ℕ} {Z : Scheme}
variable (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})

include hN hF0 in
/-- Both implications for an arbitrary representative, including P = 0.
All hypotheses are geometric, with smoothness used to recover the gradient
criterion needed by the divergence argument. -/
theorem jacobi_iff_polynomial_of_standard (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n))
    (P : Trivector (n+1)) (hP : HasStandardRepresentative ι F hF hideal π P) :
    BivectorSatisfiesJacobi (ι ≫ projToSpecCoeff ℂ n) π ↔
      SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P)) := by
  have hgrad := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hF0 hideal
  rw [polynomialJacobi_iff_hypersurfaceGlobalJacobi ι hN F hF0 P hF hgrad hideal]
  have he (U : Z.Opens) (a b : Γ(Z,U)) :
      (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ n) π).bracket U a b =
        (hypersurfaceGlobalBracket ι F P hF hideal).bracket U a b := hP U a b
  simp only [BivectorSatisfiesJacobi, he]

include hN hF0 hF hideal in
theorem jacobi_extension (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n))
    (hπ : BivectorSatisfiesJacobi (ι ≫ projToSpecCoeff ℂ n) π)
    (τ : AlgebraicBivector (ambientProjection n)) (hτ : Extends ι τ π) :
    BivectorSatisfiesJacobi (ambientProjection n) τ := by
  obtain ⟨P,hP⟩ := exists_standardRepresentative (by omega) ι F hF0 hF hideal π
  exact extension_jacobi_of_polynomial ι hN F hF0 hF hideal τ π hτ P hP
    ((jacobi_iff_polynomial_of_standard ι hN F hF0 hF hideal π P hP).mp hπ)

/-- The Schouten self-bracket on X vanishes exactly when that of the
polynomial contraction on V does. The final quantifiers require uniqueness
among *all* ambient extensions and the Poisson property of each such lift. -/
def JacobiStatement : Prop :=
  ∀ (n : ℕ), 5 ≤ n+1 → ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient n)
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (F : CubicPolynomial (n+1)) (_hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F}),
    (∀ P : ⋀[ℂ]^3 (CoordinateSpace (n+1)),
      let p := exteriorTrivectorEquiv (n+1) P
      let π := hypersurfaceBivector ι F p hF hideal
      let q := contractionCoefficients F p
      Schouten.bivectors (ι ≫ projToSpecCoeff ℂ n) π π = 0 ↔ Schouten.coefficients q q = 0) ∧
    (∀ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n),
      Schouten.bivectors (ι ≫ projToSpecCoeff ℂ n) π π = 0 →
        (∃! τ, Extends ι τ π) ∧
        ∀ τ, Extends ι τ π → Schouten.bivectors (ambientProjection n) τ τ = 0)

theorem jacobi : JacobiStatement := by
  intro n hN Z ι _ _ F hF0 hF hideal
  constructor
  · intro P
    let p := exteriorTrivectorEquiv (n+1) P
    exact (Schouten.bivectors_self_iff _ _).trans
      ((jacobi_iff_polynomial_of_standard ι hN F hF0 hF hideal _ p
        (hypersurfaceBivector_standardRepresentative ι F p hF hideal)).trans
          (Schouten.self_eq_zero_iff _ (contraction_skew F p)).symm)
  · intro π hπ
    refine ⟨existsUnique_extension ι hN F hF0 hF hideal π, ?_⟩
    intro τ hτ
    apply (Schouten.bivectors_self_iff _ _).mpr
    exact jacobi_extension ι hN F hF0 hF hideal π
      ((Schouten.bivectors_self_iff _ _).mp hπ) τ hτ

end NcCubic.Paper
