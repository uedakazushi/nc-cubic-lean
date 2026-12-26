/- Irreducible components in the actual fixed Poisson scheme. Only the
component calculation passes to radicals, via the Nullstellensatz. -/
module
public import NcCubic.PaperFermatDimension
public import NcCubic.PaperFermatSeparation
public import NcCubic.PaperFermatPoisson
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open PrimeSpectrum

variable {N : ℕ} (hN : 5 ≤ N)

include hN in
theorem radical_poisson : (poissonIdeal N).radical = ⨅ ρ : Partition N, coneIdeal ρ := by
  apply le_antisymm
  · exact le_iInf (fun ρ => Ideal.IsPrime.radical_le_iff
      (inferInstance : (coneIdeal ρ).IsPrime) |>.mpr (poisson_le_cone ρ (by omega)))
  · rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro p hp v hv
    obtain ⟨ρ,hρ⟩ := point_cover hN (MvPolynomial.aeval v) (fun {_} hg => hv _ hg)
    exact hρ (Ideal.mem_iInf.mp hp ρ)

include hN in
theorem cone_le_prime {I : Ideal (Param N)} (hp : I.IsPrime) (h : poissonIdeal N ≤ I) :
    ∃ ρ, coneIdeal ρ ≤ I := by
  classical
  have hi : Finset.univ.inf (coneIdeal (N := N)) ≤ I := by
    rw [Finset.inf_eq_iInf]
    simpa only [Finset.mem_univ, iInf_true, ← radical_poisson hN] using hp.radical_le_iff.mpr h
  obtain ⟨ρ,_,hρ⟩ := hp.inf_le'.mp hi
  exact ⟨ρ,hρ⟩

abbrev fixedQuotient (N : ℕ) := Ideal.Quotient.mkₐ ℂ (poissonIdeal N)

/-- The affine closed immersion of the product of Grassmann cones. -/
def toCone (ρ : Partition N) : Fixed N →ₐ[ℂ] Cone ρ :=
  Ideal.Quotient.liftₐ (poissonIdeal N) (coneQuotient ρ) (fun _ hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (poisson_le_cone ρ (by omega) hp))

theorem toCone_mk (ρ : Partition N) (p : Param N) :
    toCone hN ρ (fixedQuotient N p) = coneQuotient ρ p := rfl

theorem toCone_surjective (ρ : Partition N) : Function.Surjective (toCone hN ρ) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨fixedQuotient N p,rfl⟩

def component (ρ : Partition N) : Ideal (Fixed N) := RingHom.ker (toCone hN ρ).toRingHom

instance (ρ : Partition N) : (component hN ρ).IsPrime := RingHom.ker_isPrime _

def reducedComponent (ρ : Partition N) : (Fixed N ⧸ component hN ρ) ≃ₐ[ℂ] Cone ρ :=
  Ideal.quotientKerAlgEquivOfSurjective (toCone_surjective hN ρ)

theorem reducedComponent_mk (ρ : Partition N) (p : Fixed N) :
    reducedComponent hN ρ (Ideal.Quotient.mk (component hN ρ) p) = toCone hN ρ p := rfl

theorem component_mem (ρ : Partition N) (p : Param N) :
    fixedQuotient N p ∈ component hN ρ ↔ p ∈ coneIdeal ρ :=
  Ideal.Quotient.eq_zero_iff_mem

theorem component_le_iff {ρ σ : Partition N} : component hN ρ ≤ component hN σ ↔ ρ = σ := by
  constructor
  · intro h
    apply coneIdeal_le_iff.mp
    intro p hp
    exact (component_mem hN σ p).mp (h ((component_mem hN ρ p).mpr hp))
  · rintro rfl
    exact le_rfl

theorem component_le_prime {J : Ideal (Fixed N)} (hJ : J.IsPrime) : ∃ ρ, component hN ρ ≤ J := by
  let I := Ideal.comap (fixedQuotient N).toRingHom J
  have hi : poissonIdeal N ≤ I := by
    intro p hp
    change Ideal.Quotient.mk _ p ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact J.zero_mem
  obtain ⟨ρ,hρ⟩ := cone_le_prime hN (Ideal.comap_isPrime _ J) hi
  refine ⟨ρ,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact fun hp => hρ ((component_mem hN ρ p).mp hp)

theorem component_minimal (ρ : Partition N) : component hN ρ ∈ minimalPrimes (Fixed N) := by
  refine ⟨⟨inferInstance,bot_le⟩,?_⟩
  intro I hI hi
  obtain ⟨σ,hσ⟩ := component_le_prime hN hI.1
  have he := (component_le_iff hN).mp (hσ.trans hi)
  exact he ▸ hσ

theorem minimal_eq : minimalPrimes (Fixed N) = Set.range (component hN) := by
  ext I
  constructor
  · intro hi
    obtain ⟨ρ,hρ⟩ := component_le_prime hN hi.1.1
    exact ⟨ρ,le_antisymm hρ (hi.2 (component_minimal hN ρ).1 hρ)⟩
  · rintro ⟨ρ,rfl⟩
    exact component_minimal hN ρ

def locus (ρ : Partition N) : Set (PrimeSpectrum (Fixed N)) :=
  zeroLocus (component hN ρ : Set (Fixed N))

theorem locus_component (ρ : Partition N) :
    locus hN ρ ∈ irreducibleComponents (PrimeSpectrum (Fixed N)) := by
  rw [locus,zeroLocus_ideal_mem_irreducibleComponents,
    Ideal.IsPrime.radical (inferInstance : (component hN ρ).IsPrime)]
  exact component_minimal hN ρ

/-- Unordered set partitions give exactly the topological components. -/
def componentEquiv : Partition N ≃ irreducibleComponents (PrimeSpectrum (Fixed N)) :=
  Equiv.ofBijective (fun ρ => ⟨locus hN ρ, locus_component hN ρ⟩) (by
    constructor
    · intro ρ σ h
      have he : locus hN ρ = locus hN σ := congrArg Subtype.val h
      apply (component_le_iff hN).mp
      have hp : (⟨component hN σ,inferInstance⟩ : PrimeSpectrum (Fixed N)) ∈ locus hN ρ := by
        rw [he]
        exact Set.Subset.refl _
      exact hp
    · rintro ⟨Z,hZ⟩
      rw [← zeroLocus_minimalPrimes,minimal_eq hN] at hZ
      obtain ⟨_,⟨ρ,rfl⟩,rfl⟩ := hZ
      exact ⟨ρ,rfl⟩)

theorem component_dimension (ρ : Partition N) :
    topologicalKrullDim (locus hN ρ) = ((3*N - 8*count ρ : ℕ) : WithBot ℕ∞) := by
  rw [locus,Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus,
    ringKrullDim_eq_of_ringEquiv (reducedComponent hN ρ).toRingEquiv]
  exact cone_dimension ρ

end NcCubic.Paper.Fermat
