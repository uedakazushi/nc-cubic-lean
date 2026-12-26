/- A-v66, Theorem pg-bondal. -/
module
public import NcCubic.JoinFull
public import NcCubic.PaperNormal
public import NcCubic.PaperNonellipticDimension

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BlockRank JacobianBlocks
open Stacks.AlgebraicGeometry.ProjPolyChart
open Join
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Bondal
variable {n k m : ℕ} {Z S : Scheme} {g : Z ⟶ S}

/-- Alternation of the product of j+1 bracket pairs, i.e. the unnormalized
Pfaffian. Over ℂ the omitted scalar is a unit. -/
def power (π : AlgebraicBivector g) (j : ℕ) (U : Z.Opens)
    (v : Fin (j+1) × Bool → Γ(Z,U)) : Γ(Z,U) :=
  ∑ σ : Equiv.Perm (Fin (j+1) × Bool), (Equiv.Perm.sign σ : ℤ) •
    ∏ i, (algebraicBivectorBracket g π).bracket U (v (σ (i,false))) (v (σ (i,true)))

def Whole (π : AlgebraicBivector g) (n : ℕ) : Prop :=
  ∀ j : ℕ, (∀ U : Z.affineOpens, Ideal.span (Set.range (power π j U.1)) =
      (⊥ : Z.IdealSheafData).ideal U) ∧
    IsIso (⊥ : Z.IdealSheafData).subschemeι ∧
    (2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (⊥ : Z.IdealSheafData).subscheme)

theorem zero (g : Z ⟶ S) (hd : topologicalKrullDim Z = n) :
    Whole (0 : AlgebraicBivector g) n := by
  intro j
  refine ⟨?_,inferInstance,?_⟩
  · intro U
    change _ = (⊥ : Ideal _)
    rw [Ideal.span_eq_bot]
    rintro _ ⟨v,rfl⟩
    simp [power]
  · intro hj
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (⊥ : Z.IdealSheafData).subschemeι.homeomorph.isHomeomorph, hd]
    exact_mod_cast hj

variable {F : Poly k m} {f : Potentials k m}

def Inside (hF : F.IsHomogeneous 3) (f : Potentials k m) (j : ℕ) : Prop :=
  ∃ (p : Fin k → Ternary) (hc : ∀ s, Curve (planes f s) (p s)) (T : Finset (Fin k)),
    T.card = j+1 ∧ (joinIdeal T m hc).toIdeal = vanishingIdeal ℂ {x | Product T m p x} ∧
    IsIntegral (scheme (joinIdeal T m hc)) ∧
    topologicalKrullDim (scheme (joinIdeal T m hc)) = ↑(2*j+1) ∧
    ∃ r : scheme (joinIdeal T m hc) ⟶ (rankIdeal hF j).subscheme,
      IsClosedImmersion r ∧ r ≫ (rankIdeal hF j).subschemeι = inclusion (joinIdeal T m hc)

def Bounds (hF : F.IsHomogeneous 3) (f : Potentials k m) (n : ℕ) : Prop :=
  ∀ j : ℕ, Degeneracy.Represents (rankIdeal hF j) (Degeneracy.restrictedZero F (j+1)) ∧
    (j < k → Inside hF f j) ∧ (k ≤ j → rankIdeal hF j = Degeneracy.cubicIdeal hF) ∧
    (2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (rankIdeal hF j).subscheme)

theorem bounds (hF : F.IsHomogeneous 3) (hs : Degeneracy.Isolated F) (hn : 3 ≤ n)
    (he : n+2 = 3*k+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) : Bounds hF f n := by
  intro j
  refine ⟨Degeneracy.restricted_sheaf hF _ hs, ?_, full hF, ?_⟩
  · intro hj
    obtain ⟨p,hp⟩ := curves hf
    obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
      (show j+1 ≤ (Finset.univ : Finset (Fin k)).card by simpa using hj)
    obtain ⟨hi,hd,hr,_⟩ := join_in_rank hF hf hsum hp hT
    exact ⟨p,hp,T,hT,joinIdeal_eq T m hp,hi,hd,hr⟩
  · intro hj
    rcases lt_or_ge j k with h|h
    · obtain ⟨p,hp⟩ := curves hf
      obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
        (show j+1 ≤ (Finset.univ : Finset (Fin k)).card by simpa using h)
      exact (join_in_rank hF hf hsum hp hT).2.2.2
    · rw [full hF h,dim_cubic hF hs hn he]
      exact_mod_cast hj

end Bondal

/-- The zero case uses the actual brackets on all affine opens of Z.
For a nonzero Poisson section all loci are given in the same adapted
coordinates as its standard representative and its two generic ranks. -/
def BondalStatement : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (Z : Scheme) (ι : Z ⟶ ProjectiveAmbient (n+1))
    [IsClosedImmersion ι] [Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (F : CubicPolynomial (n+2)) (_hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ (n+1))), BivectorSatisfiesJacobi _ π →
    (π = 0 → Bondal.Whole π n) ∧
    (π ≠ 0 → ∃ D : BlockData F, NormalDisplay ι F hF hi π D ∧
      (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F D.tensor) g q)
          D.basis = blockBracket D.f (polynomialInBasis g D.basis) (polynomialInBasis q D.basis)) ∧
      ∃ h : (polynomialInBasis F D.basis).IsHomogeneous 3,
        DegeneracyConclusion _ h D.f ∧ Bondal.Bounds h D.f n)

theorem bondal : BondalStatement := by
  intro n hn Z ι _ _ F hne hF hi π hj
  have hg := ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi
  constructor
  · rintro rfl
    exact Bondal.zero _ (Nonelliptic.projective_dimension ι hF hne hg hi)
  · intro hπ
    obtain ⟨D,hD⟩ := (normal (n+1) (by omega) Z ι F hne hF hi).1 π hπ hj
    have hs := (PlaneGradient.isolated_in_basis_iff F D.basis).mpr hg
    have h : (polynomialInBasis F D.basis).IsHomogeneous 3 := by
      rw [D.sum_eq]
      exact PlaneGradient.total_homogeneous D.f D.degree
    exact ⟨D,hD,normalForm_bracket_covariance F D.tensor D.basis D.f D.block D.sum_eq,
      h,degeneracyConclusion h hs D.degree D.sum_eq,
      Bondal.bounds h hs hn D.size_eq D.degree D.sum_eq⟩

end NcCubic.Paper
