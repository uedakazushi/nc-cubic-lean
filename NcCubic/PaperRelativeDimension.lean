/- Actual Krull dimension of every reduced rank stratum in the space
of pairs. We use the prime defining its closure, then pass to the open
stratum by the local dimension formula for varieties over a field. -/
module
public import NcCubic.PaperRelativeStrata
public import NcCubic.PaperFermatDimension
public import StacksFrontier.Topology.Dimension.Krull

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open PrimeSpectrum TopologicalSpace Module FermatDimensions
attribute [local instance] Family.coeffFintype

theorem dimension_open {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsDomain A] {U : Set (PrimeSpectrum A)} (ho : IsOpen U) (hu : U.Nonempty) :
    ringKrullDim A ≤ topologicalKrullDim U := by
  obtain ⟨x,hx⟩ := hu
  have h : ringKrullDim A ≤ localKrullDim (PrimeSpectrum A) x := by
    rw [← topologicalKrullDim_eq_ringKrullDim,
      (localKrullDim_eq_iSup_irreducibleComponents_and_eq_iInf_height ℂ x).1]
    refine le_iSup₂_of_le Set.univ ⟨?_,Set.mem_univ x⟩ ?_
    · rw [irreducibleComponents_eq_singleton]
      exact Set.mem_singleton _
    · exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.ge
  exact h.trans (iInf_le_of_le U (iInf_le_of_le ho (iInf_le _ hx)))

theorem dimension_locallyClosed {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {S : Set (PrimeSpectrum A)} (hl : IsLocallyClosed S) (hi : IsIrreducible S) :
    topologicalKrullDim S = topologicalKrullDim (closure S) := by
  let I := vanishingIdeal S
  have : I.IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hi
  let f := comap (Ideal.Quotient.mk I)
  have hr : Set.range f = closure S := by
    rw [show f = _ from rfl,range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker,zeroLocus_vanishingIdeal_eq_closure]
  have he : Topology.IsEmbedding f :=
    isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have ho : IsOpen (f ⁻¹' S) := by
    obtain ⟨U,Z,hu,hz,hS⟩ := hl
    have ht : Set.range f ⊆ Z := by
      rw [hr]
      exact closure_minimal (hS ▸ Set.inter_subset_right) hz
    rw [hS,Set.preimage_inter,Set.preimage_eq_univ_iff.mpr ht,Set.inter_univ]
    exact hu.preimage he.continuous
  have hn : (f ⁻¹' S).Nonempty := by
    obtain ⟨x,hx⟩ := hi.1
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range f by rw [hr]; exact subset_closure hx)
    exact ⟨y,hx⟩
  refine le_antisymm (topologicalKrullDim_le_of_subset subset_closure) ?_
  rw [← zeroLocus_vanishingIdeal_eq_closure,
    Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus]
  exact (dimension_open ho hn).trans
    (he.restrict (show Set.MapsTo f (f ⁻¹' S) S from fun _ h => h)).isInducing.topologicalKrullDim_le

variable {N k m : ℕ}

def pairDimension (N k : ℕ) : ℕ := k*(3*N-8) + finrank ℂ (Allowed k (N-3*k))

def indices (h : 3*k ≤ N) : Fin N ≃ BlockIndex k (N-3*k) :=
  Fintype.equivOfCardEq (by simp [BlockIndex,Nat.mul_comm]; omega)

theorem pairDimension_formula (hN : 3 ≤ N) (hle : 3*k ≤ N) :
    (pairDimension N k : ℤ) - (N:ℤ)^2 = relativeDim N k := by
  have he := card_chart (indices hle) hN (by omega)
  rw [Fintype.card_sum,card_slots _ hN,Fintype.card_fin] at he
  exact he

theorem dimension_chart (e : Fin N ≃ BlockIndex k m) :
    ringKrullDim (ClosureRing e) = (Fintype.card (ChartVar e) : WithBot ℕ∞) := by
  have : Algebra.FiniteType ℂ (Ambient N) := finiteType N
  have : Algebra.FiniteType ℂ (ClosureRing e) := Algebra.FiniteType.quotient ℂ (chartIdeal e)
  rw [Fermat.dimension_eq (embed e) (embed_injective e) (parameters e) (parameters_injective e),
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,ENat.card_eq_coe_fintype_card]
  rfl

theorem closure_dimension (hN : 3 ≤ N) (hk : 1 ≤ k) (hle : 3*k ≤ N) :
    topologicalKrullDim (closure (stratum N k)) = (pairDimension N k : WithBot ℕ∞) := by
  rw [stratum_closure (indices hle) hk (by omega),
    Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus,
    dimension_chart,Fintype.card_sum,card_slots _ hN,Fintype.card_fin]
  rfl

theorem stratum_dimension (hN : 3 ≤ N) (hk : 1 ≤ k) (hle : 3*k ≤ N) :
    topologicalKrullDim (stratum N k) = (pairDimension N k : WithBot ℕ∞) := by
  have : Algebra.FiniteType ℂ (Ambient N) := finiteType N
  rw [dimension_locallyClosed (locallyClosed_stratum (by omega) _)
    (stratum_irreducible (by omega) hk hle)]
  exact closure_dimension hN hk hle

end NcCubic.Paper.Relative
