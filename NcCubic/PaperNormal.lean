/- A-v66, Theorem pg-normal (also pthm:normal-form). -/
module
public import NcCubic.Completion
public import NcCubic.PaperJacobi
public import NcCubic.NormalData
public import NcCubic.NormalRank

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open Geometry.CotangentCoordinates ChartEvaluation
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem bracket_ext {X : Scheme} (B C : StructureSheafBracket X)
    (h : ∀ U a b, B.bracket U a b = C.bracket U a b) : B = C := by
  cases B
  cases C
  congr
  exact funext fun U => funext fun a => funext fun b => h U a b

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})

/-- Both ranks are evaluated on the given sections. They use the same
tensor and the same coordinates as the polynomial bracket formulas. -/
def NormalDisplay (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n)) (D : BlockData F) : Prop :=
  D.Formulas ∧ HasStandardRepresentative ι F hF hideal π D.tensor ∧
  ∃ τ : AlgebraicBivector (ambientProjection n), Extends ι τ π ∧
    (∀ τ', Extends ι τ' π → τ' = τ) ∧
    BivectorSatisfiesJacobi (ambientProjection n) τ ∧
    algebraicBivectorBracket (ambientProjection n) τ = contractionProjectiveBracket F D.tensor hF ∧
    GenericRanks ι F D.tensor hF hideal (algebraicBivectorBracket (ambientProjection n) τ)
      (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ n) π) (2*D.k)

include hN hF0 in
theorem normalDisplay_of_standard (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n))
    (hj : BivectorSatisfiesJacobi _ π) (D : BlockData F)
    (hp : HasStandardRepresentative ι F hF hideal π D.tensor) :
    NormalDisplay ι F hF hideal π D := by
  obtain ⟨τ,hτ,hu⟩ := existsUnique_extension ι hN F hF0 hF hideal π
  have he := bracket_ext _ _ (extension_bracket_of_standard ι hN F hF0 hF hideal τ π hτ D.tensor hp)
  refine ⟨D.formulas, hp, τ, hτ, hu, jacobi_extension ι hN F hF0 hF hideal π hj τ hτ, he, ?_⟩
  rw [he]
  exact genericRanks ι F D.tensor hF hideal hN hF0 _ hp D.positive D.size_eq D.basis
    D.f D.degree D.block D.sum_eq

/-- The forward implication starts from an arbitrary nonzero Poisson
section. In the converse the coordinates and the decomposition of F
are supplied, and that exact datum realizes the constructed section. -/
def NormalStatement : Prop :=
  ∀ (n : ℕ), 5 ≤ n+1 → ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient n)
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (F : CubicPolynomial (n+1)) (_hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F}),
    (∀ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n), π ≠ 0 → BivectorSatisfiesJacobi _ π →
      ∃ D : BlockData F, NormalDisplay ι F hF hideal π D) ∧
    (∀ D : BlockData F, ∃ π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ n),
      π ≠ 0 ∧ BivectorSatisfiesJacobi _ π ∧ NormalDisplay ι F hF hideal π D)

theorem normal : NormalStatement := by
  intro n hN Z ι _ _ F hF0 hF hideal
  obtain ⟨forward,reverse⟩ := theorem113 n hN Z ι F hF0 hF hideal
  constructor
  · intro π hπ hj
    obtain ⟨P,hb,hp⟩ := forward π hπ hj
    obtain ⟨D,rfl⟩ := BlockData.of_form hb
    exact ⟨D,normalDisplay_of_standard ι hN F hF0 hF hideal π hj D hp⟩
  · intro D
    obtain ⟨π,hπ,hj,hp⟩ := reverse D.tensor D.form
    exact ⟨π,hπ,hj,normalDisplay_of_standard ι hN F hF0 hF hideal π hj D hp⟩

end NcCubic.Paper
