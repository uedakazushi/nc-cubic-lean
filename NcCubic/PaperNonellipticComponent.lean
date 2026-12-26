/- Scheme-theoretic component and smoothness at the sum. The proof
exhibits a (nonempty) principal open where restriction to the plane is
an isomorphism, and computes the generic local ring as a field. -/
module

public import NcCubic.PaperNonellipticDeterminant
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial

/-- Coordinate algebra of the full Jacobi zero scheme, before reduction. -/
abbrev Fixed (ε : Kind) := Param ⧸ poissonIdeal ε

def restrict (ε : Kind) : Fixed ε →ₐ[ℂ] Two :=
  Ideal.Quotient.liftₐ (poissonIdeal ε) project (fun _ hp => poissonIdeal_le_plane ε hp)

def atSum (ε : Kind) : Fixed ε →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (poissonIdeal ε) (atPoint v₀)
    (fun _ hp => plane_atPoint (poissonIdeal_le_plane ε hp))

theorem restrict_mk (ε : Kind) (p : Param) :
    restrict ε (Ideal.Quotient.mk (poissonIdeal ε) p) = project p := rfl

theorem atSum_mk (ε : Kind) (p : Param) :
    atSum ε (Ideal.Quotient.mk (poissonIdeal ε) p) = atPoint v₀ p := rfl

theorem restrict_surjective (ε : Kind) : Function.Surjective (restrict ε) := by
  intro y
  obtain ⟨x,rfl⟩ := project_surjective y
  exact ⟨Ideal.Quotient.mk _ x, restrict_mk ε x⟩

def component (ε : Kind) : Ideal (Fixed ε) := RingHom.ker (restrict ε).toRingHom
def sumPoint (ε : Kind) : Ideal (Fixed ε) := RingHom.ker (atSum ε).toRingHom

instance (ε : Kind) : (component ε).IsPrime :=
  RingHom.ker_isPrime (restrict ε).toRingHom
instance (ε : Kind) : (sumPoint ε).IsPrime :=
  RingHom.ker_isPrime (atSum ε).toRingHom

theorem component_le_sumPoint (ε : Kind) : component ε ≤ sumPoint ε := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact fun hp => plane_atPoint (show p ∈ planeIdeal from hp)

def componentEquiv (ε : Kind) : (Fixed ε ⧸ component ε) ≃ₐ[ℂ] Two :=
  Ideal.quotientKerAlgEquivOfSurjective (restrict_surjective ε)

theorem component_denominator (ε : Kind) :
    ∃ D : Fixed ε, D ∉ sumPoint ε ∧ ∀ x ∈ component ε, D * x = 0 := by
  obtain ⟨D,hD,h⟩ := common_denominator ε
  refine ⟨Ideal.Quotient.mk _ D, ?_, ?_⟩
  · intro h0
    exact one_ne_zero (hD.symm.trans h0)
  · intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hp
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h p hp)

theorem component_minimal (ε : Kind) : component ε ∈ minimalPrimes (Fixed ε) := by
  obtain ⟨D,hD,h⟩ := component_denominator ε
  refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
  rintro J ⟨hJ,_⟩ hJC x hx
  have h0 : D*x ∈ J := (h x hx).symm ▸ Ideal.zero_mem J
  exact (hJ.mem_or_mem h0).resolve_left (fun hd => hD (component_le_sumPoint ε (hJC hd)))

/-- Reduced even at the generic point of the ambient scheme along this component. -/
theorem component_generic (ε : Kind) :
    IsField (Localization.AtPrime (component ε)) := by
  obtain ⟨D,hD,h⟩ := component_denominator ε
  have hd : D ∉ component ε := fun hd => hD (component_le_sumPoint ε hd)
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  exact (IsLocalization.map_eq_zero_iff (component ε).primeCompl _ x).mpr
    ⟨⟨D,hd⟩,h x hx⟩

/-- The map induced by the inclusion of the plane becomes an isomorphism. -/
theorem component_open (ε : Kind) :
    ∃ D : Fixed ε, D ∉ sumPoint ε ∧ Function.Bijective (Localization.awayMapₐ (restrict ε) D) := by
  obtain ⟨D,hD,h⟩ := component_denominator ε
  refine ⟨D,hD,?_⟩
  change Function.Bijective (Localization.awayMap (restrict ε).toRingHom D)
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro x hx
    exact ⟨1, by rw [pow_one]; exact h x hx⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := restrict_surjective ε y
    exact ⟨x,0,by rw [pow_zero, one_mul]; rfl⟩

theorem smooth_sum (ε : Kind) : Algebra.IsSmoothAt ℂ (sumPoint ε) := by
  obtain ⟨D,hD,h⟩ := component_open ε
  let e := AlgEquiv.ofBijective _ h
  have : Algebra.Smooth Two (Localization.Away (restrict ε D)) :=
    Algebra.Smooth.of_isLocalization_Away (restrict ε D)
  have : Algebra.Smooth ℂ (Localization.Away (restrict ε D)) :=
    Algebra.Smooth.comp ℂ Two _
  have hs : Algebra.Smooth ℂ (Localization.Away D) := Algebra.Smooth.of_equiv e.symm
  have : Algebra.FinitePresentation ℂ (Fixed ε) := Algebra.FinitePresentation.quotient
    (JacobiEquations.equationsIdeal_fg (map C (cubic ε)) (JacobiEquations.universal 7 ℂ))
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hs)
    (show (⟨sumPoint ε,inferInstance⟩ : PrimeSpectrum (Fixed ε)) ∈
      PrimeSpectrum.basicOpen D from (PrimeSpectrum.mem_basicOpen _ _).mpr hD)

end NcCubic.Paper.Nonelliptic
