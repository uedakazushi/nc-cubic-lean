/- From primes in the punctured local cone to projective points.
Taking the homogeneous core gives a continuous map whose image will be
the whole projective complete intersection. -/
module

public import NcCubic.PaperZeroCIProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Cone
open MvPolynomial AlgebraicGeometry CriticalCover
open IsLocalRing (maximalIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type}

abbrev S (σ : Type) := MvPolynomial σ ℂ
abbrev grading (σ : Type) := homogeneousSubmodule σ ℂ
abbrev origin (σ : Type) := vanishingIdeal ℂ ({0} : Set (σ → ℂ))

theorem irrelevant : (HomogeneousIdeal.irrelevant (grading σ)).toIdeal = origin σ := by
  ext g
  rw [HomogeneousIdeal.mem_iff,HomogeneousIdeal.mem_irrelevant_iff,
    origin,mem_vanishingIdeal_singleton_iff]
  rw [GradedRing.proj_apply]
  change (MvPolynomial.decomposition.decompose' g 0 : MvPolynomial σ ℂ) = 0 ↔ _
  rw [MvPolynomial.decomposition.decompose'_apply]
  rw [homogeneousComponent_zero,aeval_zero]
  simp [constantCoeff]

theorem le_origin (I : GrIdeal σ) (hp : I.toIdeal ≠ ⊤) : I.toIdeal ≤ origin σ := by
  intro g hg
  rw [origin, mem_vanishingIdeal_singleton_iff, aeval_zero]
  have hh := homogeneousComponent_mem_of_mem I.isHomogeneous hg 0
  rw [homogeneousComponent_zero] at hh
  change g.coeff 0 = 0
  by_contra hn
  exact hp (I.toIdeal.eq_top_of_isUnit_mem hh ((isUnit_iff_ne_zero.mpr hn).map C))

variable {A : Type} [CommRing A] [IsLocalRing A] (φ : S σ →+* A)

def punctured (A : Type) [CommRing A] [IsLocalRing A] :=
  {p : PrimeSpectrum A | p.asIdeal ≠ maximalIdeal A}

def toProj (h : ∀ p : punctured A, (p.val.asIdeal.comap φ) ≠ origin σ)
    (p : punctured A) : space σ :=
  ⟨Ideal.homogeneousCore (grading σ) (p.val.asIdeal.comap φ),
    (show (p.val.asIdeal.comap φ).IsPrime from inferInstance).homogeneousCore, by
      intro hi
      have he : origin σ ≤ p.val.asIdeal.comap φ := by
        rw [← irrelevant]
        exact le_trans (show _ ≤ _ from hi) (Ideal.toIdeal_homogeneousCore_le _ _)
      exact h p ((show (origin σ).IsMaximal from inferInstance).eq_of_le
        (show (p.val.asIdeal.comap φ).IsPrime from inferInstance).ne_top he).symm⟩

theorem continuous_toProj (h : ∀ p : punctured A, (p.val.asIdeal.comap φ) ≠ origin σ) :
    Continuous (toProj φ h) := by
  apply (ProjectiveSpectrum.isTopologicalBasis_basic_opens (grading σ)).continuous_iff.mpr
  rintro _ ⟨g,rfl⟩
  change IsOpen (toProj φ h ⁻¹' ((Proj.basicOpen (grading σ) g : Set (space σ))))
  rw [Proj.basicOpen_eq_iSup_proj, TopologicalSpace.Opens.coe_iSup, Set.preimage_iUnion]
  apply isOpen_iUnion
  intro n
  let u := GradedRing.proj (grading σ) n g
  have hu : u ∈ grading σ n := (DirectSum.decompose (grading σ) g n).2
  have he : toProj φ h ⁻¹' (Proj.basicOpen (grading σ) u : Set (space σ)) =
      Subtype.val ⁻¹' (PrimeSpectrum.basicOpen (φ u) : Set (PrimeSpectrum A)) := by
    ext p
    change u ∉ (toProj φ h p).asHomogeneousIdeal ↔ φ u ∉ p.val.asIdeal
    apply not_congr
    exact ⟨fun hx => Ideal.toIdeal_homogeneousCore_le (grading σ) (p.val.asIdeal.comap φ) hx,
      fun hx => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n,hu⟩ hx⟩
  rw [he]
  exact PrimeSpectrum.isOpen_basicOpen.preimage continuous_subtype_val

end NcCubic.Paper.ResidualZero.Cone
