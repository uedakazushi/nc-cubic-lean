/- The ambient Euler quotient and the two vanishings, A-v66, lem:pg-euler. -/
module
public import NcCubic.PaperEulerBracket
public import NcCubic.Geometry.BufferedQuadraticLift
public import NcCubic.PaperEulerIso
public import NcCubic.Geometry.QuadraticProjectiveComparison
public import NcCubic.Geometry.BivectorFaithfulnessCanonical

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
open Geometry.CotangentCoordinates
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard
attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000
set_option Elab.async false

namespace Euler
open Stacks.AlgebraicGeometry.ProjTwistRank

/-- Genuine global sections of ⋀²T with scalars restricted along ℂ → Γ(ℙ,𝒪). -/
abbrev Sections (n : ℕ) :=
  (twistCoefficientSections ℂ n).obj (bivectorSheaf (ambientProjection n))

/-- The coefficient tensors give the global sections in the middle of
the exterior Euler sequence, with the actual ordered wedge normalization. -/
def positiveSections (n : ℕ) :
    QuadraticFields (n+1) ≃ₗ[ℂ]
      (twistCoefficientSections ℂ n).obj
        (Stacks.AlgebraicGeometry.ProjTwistRank.wedge ℂ n (twistSum ℂ n 1 (n+1)) 2) :=
  (bivectorCoordinates (n+1)).trans
    (ProjectiveQuadraticSections.quadraticSectionsEquiv ℂ n (n+1)).symm

theorem representative_positiveSections (n : ℕ) (B : QuadraticFields (n+1)) :
    quadraticRepresentative n (positiveSections n B) = entry B := by
  unfold quadraticRepresentative positiveSections
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

open Geometry.QuadraticEulerLift
variable (n : ℕ)
    (eN : SheafExteriorFrame.sum (X := CanonicalTwistDuality.projective ℂ n)
      (twistObj ℂ n 1) (n+1) ≅ negativeEulerDual n)

/-- Actual projectivization via the exterior square of the Euler quotient. -/
def rawProjectivize : QuadraticFields (n+1) →ₗ[ℂ] Sections n :=
  ((twistCoefficientSections ℂ n).map (quadraticExteriorMap (ambientProjection n) (n+1)
    (eN.hom ≫
      eulerTangentMap ℂ n))).hom.comp (positiveSections n).toLinearMap

theorem rawProjectivize_surjective (hn : 3 ≤ n) :
    Function.Surjective (rawProjectivize n eN) := by
  intro τ
  obtain ⟨σ,hσ⟩ := quadraticExteriorMap_global_surjective hn
    eN τ
  obtain ⟨B,rfl⟩ := (positiveSections n).surjective σ
  exact ⟨B,hσ⟩

private theorem ambient_congr {n : ℕ}
    {q r : Fin (n+1) → Fin (n+1) → CubicPolynomial (n+1)}
    (hq : ∀ i j, (q i j).IsHomogeneous 2) (hr : ∀ i j, (r i j).IsHomogeneous 2)
    (he : q = r) (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
    (ambientProjectiveBracket q hq).bracket U a b =
      (ambientProjectiveBracket r hr).bracket U a b := by
  subst r
  rfl

theorem rawProjectivize_apply (B : QuadraticFields (n+1)) :
    rawProjectivize n eN B =
      (quadraticExteriorMap (ambientProjection n) (n+1)
        (eN.hom ≫ eulerTangentMap ℂ n)).val.app (op ⊤) (positiveSections n B) := rfl

/-- Evaluation of the linear map is the bracket of the tensor's coefficients,
on all opens of the actual projective space. -/
theorem rawProjectivize_bracket
    (haction : HasCanonicalRatioAction (eN.hom ≫ eulerTangentMap ℂ n))
    (B : QuadraticFields (n+1)) (U : (ProjectiveAmbient n).Opens)
    (a b : Γ(ProjectiveAmbient n,U)) :
    (algebraicBivectorBracket (X := CanonicalTwistDuality.projective ℂ n)
      (ambientProjection n) (rawProjectivize n eN B)).bracket U a b =
      (ambientProjectiveBracket (entry B) (entry_degree B)).bracket U a b := by
  rw [rawProjectivize_apply]
  exact Eq.trans
    (QuadraticProjectiveComparison.quadratic_bracket_all_opens_of_actions
      (eN.hom ≫ eulerTangentMap ℂ n) haction (positiveSections n B) U a b)
    (ambient_congr (n := n) (q := quadraticRepresentative n (positiveSections n B))
      (r := entry B) (quadraticRepresentative_homogeneous n (positiveSections n B))
      (entry_degree B) (representative_positiveSections n B) U a b)

/-- Projectivization via a comparison with the canonical Euler action.
The bracket theorem below determines the result independently of this choice. -/
def projectivize : QuadraticFields (n+1) →ₗ[ℂ] Sections n :=
  rawProjectivize n (existsComparison n).choose

theorem projectivize_surjective (hn : 3 ≤ n) :
    Function.Surjective (projectivize n) :=
  rawProjectivize_surjective n (existsComparison n).choose hn

theorem projectivize_bracket (B : QuadraticFields (n+1))
    (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)) :
    (algebraicBivectorBracket (X := CanonicalTwistDuality.projective ℂ n)
      (ambientProjection n) (projectivize n B)).bracket U a b =
      (ambientProjectiveBracket (entry B) (entry_degree B)).bracket U a b :=
  rawProjectivize_bracket n (existsComparison n).choose
    (existsComparison n).choose_spec B U a b

end Euler
end NcCubic.Paper
