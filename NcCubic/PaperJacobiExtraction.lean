/- The unique ambient extension itself is the projectivized contraction. -/
module
public import NcCubic.PaperRepresentation
public import NcCubic.Geometry.GeometricConverse

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Geometry.CotangentCoordinates Geometry.NormalTangencyExtraction
open Geometry.ProjectiveCoordinateDerivatives
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n : ℕ} {Z : Scheme}

/-- The intrinsic operation of an ambient lift pulls back through the closed
immersion on all opens. -/
theorem bracket_pullback_of_extension (ι : Z ⟶ ProjectiveAmbient n)
    (τ : AlgebraicBivector (ambientProjection n))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) (hτ : Extends ι τ π)
    (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
    (ι.app U).hom ((algebraicBivectorBracket (ambientProjection n) τ).bracket U a b) =
      (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ n) π).bracket
        (ι ⁻¹ᵁ U) ((ι.app U).hom a) ((ι.app U).hom b) :=
  (algebraicBivectorBracket_pullback_of_extends ι (ambientProjection n)
    (projectiveCotangent_locallyFreeOfRank n).isFiniteLocallyFree
    τ (toNativeBivector ι π) hτ U a b).trans
    (toNativeBivector_bracket ι π _ _ _)

/-- A genuine ambient extension admits a *horizontal* representative with
the right bracket on projective space, not just after restriction to X. -/
theorem exists_ambient_contraction_of_quadratic
    (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hgrad : HasIsolatedGradientZero F)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
    (τ : AlgebraicBivector (ambientProjection n))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) (hτ : Extends ι τ π)
    (q : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1))
    (hd : ∀ i j, (q i j).IsHomogeneous 2)
    (hs : ∀ i j, q j i = -q i j)
    (he : ∀ (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)),
      (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
        (ambientProjectiveBracket q hd).bracket U a b) :
    ∃ P : Trivector (n+1), ∀ (U : (ProjectiveAmbient n).Opens)
      (a b : Γ(ProjectiveAmbient n,U)),
      (algebraicBivectorBracket (ambientProjection n) τ).bracket U a b =
        (contractionProjectiveBracket F P hF).bracket U a b := by
  have hdiv : ∀ i j, F ∣ eulerWedge1 (gradientContract2 F q) i j := by
    apply eulerTangency_divisible_of_normal_pullback_zero ι F hF hideal q hd hs
    intro i j
    exact structureSheafBracket_pullback_zero_left_of_extends ι (ambientProjection n)
      (projectiveCotangent_locallyFreeOfRank n).isFiniteLocallyFree
      τ (toNativeBivector ι π) hτ (ambientProjectiveBiderivation q hd hs).toStructureSheafBracket
      (fun U a b => (congrArg (fun D : StructureSheafBracket (ProjectiveAmbient n) =>
        D.bracket U a b) (ambientProjectiveBiderivation_toBracket q hd hs)).trans (he U a b).symm)
      (coordinateOpen i) (normalSection F hF i) (coordinateRatio i j)
      (normalSection_pullback_zero ι F hF hideal i)
  obtain ⟨P,hP⟩ := exists_constantRepresentative_of_tangency F hF0 hF hgrad q hs hd hdiv
  exact ⟨P, fun U a b => (he U a b).trans (hP U a b).symm⟩

end NcCubic.Paper
