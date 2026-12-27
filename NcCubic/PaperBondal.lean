/- A-v66, Theorem pg-bondal. All dimensions and closed immersions in the
conclusion refer to the original section on the given projective cubic. -/
module
public import NcCubic.PaperBondalComparison
public import NcCubic.PaperBondalComponent

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BlockRank JacobianBlocks
open Stacks.AlgebraicGeometry.ProjPolyChart
open Geometry.CotangentCoordinates Fibres.Weighted.Coordinates
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 400000

namespace Bondal
variable {n : ℕ} {Z S : Scheme} {g : Z ⟶ S}

/-- The component formulation and the dimension inequality in the paper. -/
def Dimension (π : AlgebraicBivector g) (n : ℕ) : Prop :=
  ∀ j : ℕ, 2*j < n →
    ↑(2*j+1) ≤ topologicalKrullDim (powerIdeal π j).subscheme ∧
    ∃ W ∈ irreducibleComponents (powerIdeal π j).subscheme, ↑(2*j+1) ≤ topologicalKrullDim W

theorem dimension (π : AlgebraicBivector g)
    (h : ∀ j : ℕ, 2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (powerIdeal π j).subscheme) :
    Dimension π n :=
  fun j hj => ⟨h j hj, exists_component _ (2*j) (h j hj)⟩

/-- No auxiliary section or equation in adapted coordinates is required
as input. The comparison uses the unique ambient extension of π. -/
def Intrinsic {F : CubicPolynomial (n+2)} (ι : Z ⟶ ProjectiveAmbient (n+1))
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))) (D : BlockData F)
    (h : (polynomialInBasis F D.basis).IsHomogeneous 3) : Prop :=
  OriginalBounds (k := D.k) (m := D.m) (ι ≫ (ambientIso D.basis).inv) π D.f n ∧
  ∃! τ : AlgebraicBivector (ambientProjection (n+1)), Extends ι τ π ∧
    Comparison (F := F) ι D.basis τ π h

variable (ι : Z ⟶ ProjectiveAmbient (n+1)) [IsClosedImmersion ι]
    {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1)))

theorem intrinsic (D : BlockData F) (hD : NormalDisplay ι F hF hi π D)
    (h : (polynomialInBasis F D.basis).IsHomogeneous 3) (hb : Bounds h D.f n) :
    Intrinsic ι π D h := by
  obtain ⟨τ,he,hu,_,hτ,_⟩ := hD.2.2
  have hc := comparison ι hF hi D.tensor D.basis D.f D.block D.sum_eq τ hτ π he h
  have hr := BondalRatio.adapted_kernel ι hF hi D.basis h
  exact ⟨transport _ π h hr (fun j => (hc j).2.2.1) hb,
    τ,⟨he,hc⟩,fun τ' ht => hu τ' ht.1⟩

end Bondal

/-- For nonzero π the joins on the original scheme commute with the
given immersion followed by the change of coordinates. The dimension bound
and the component assertion also cover the zero Poisson structure. -/
def BondalStatement : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient (n+1))
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (F : CubicPolynomial (n+2)) (_hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))), BivectorSatisfiesJacobi _ π →
    Bondal.Dimension π n ∧
    (π = 0 → Bondal.Whole π n ∧ ∀ j, Bondal.powerIdeal π j = ⊥) ∧
    (π ≠ 0 → ∃ D : BlockData F, NormalDisplay ι F hF hi π D ∧
      (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F D.tensor) g q)
          D.basis = blockBracket D.f (polynomialInBasis g D.basis) (polynomialInBasis q D.basis)) ∧
      ∃ h : (polynomialInBasis F D.basis).IsHomogeneous 3,
        DegeneracyConclusion _ h D.f ∧ Bondal.Bounds h D.f n ∧ Bondal.Intrinsic ι π D h)

theorem bondal : BondalStatement := by
  intro n hn Z ι _ _ F hne hF hi π hj
  have hg := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi
  by_cases hπ : π = 0
  · subst π
    have hw := Bondal.zero (ι ≫ projToSpecCoeff ℂ (n+1))
      (Nonelliptic.projective_dimension ι hF hne hg hi)
    refine ⟨Bondal.dimension _ ?_,fun _ => ⟨hw,Bondal.powerIdeal_zero _⟩,
      fun h => (h rfl).elim⟩
    intro j hj
    rw [Bondal.powerIdeal_zero]
    exact (hw j).2.2 hj
  obtain ⟨D,hD⟩ := (normal (n+1) (by omega) Z ι F hne hF hi).1 π hπ hj
  have hs := (PlaneGradient.isolated_in_basis_iff F D.basis).mpr hg
  have h := BlockHessian.homogeneous_in_basis hF D.basis
  have hb := Bondal.bounds h hs hn D.size_eq D.degree D.sum_eq
  have ht := Bondal.intrinsic ι hF hi π D hD h hb
  exact ⟨Bondal.dimension π (fun j => (ht.1 j).2.2), fun e => (hπ e).elim,
    fun _ => ⟨D,hD,normalForm_bracket_covariance F D.tensor D.basis D.f D.block D.sum_eq,
      h,degeneracyConclusion h hs D.degree D.sum_eq,hb,ht⟩⟩

end NcCubic.Paper
