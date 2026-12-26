/- The punctured spectrum of the cone localized at the vertex maps
continuously onto the projective scheme. -/
module

public import NcCubic.PaperZeroCICone

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Cone
open MvPolynomial AlgebraicGeometry CriticalCover
open IsLocalRing (maximalIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type}

abbrev T (σ : Type) := Localization.AtPrime (origin σ)
abbrev loc (σ : Type) := algebraMap (S σ) (T σ)
abbrev ideal (I : GrIdeal σ) := I.toIdeal.map (loc σ)
abbrev ring (I : GrIdeal σ) := T σ ⧸ ideal I
abbrev into (I : GrIdeal σ) := (Ideal.Quotient.mk (ideal I)).comp (loc σ)

variable (I : GrIdeal σ) [IsLocalRing (ring I)]

theorem vertex_image : (origin σ).map (into I) = maximalIdeal (ring I) := by
  rw [into, ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal,
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]

theorem vertex_preimage : (maximalIdeal (ring I)).comap (into I) = origin σ := by
  have hp : ((maximalIdeal (ring I)).comap (into I)).IsPrime := inferInstance
  exact ((show (origin σ).IsMaximal from inferInstance).eq_of_le hp.ne_top
    (Ideal.map_le_iff_le_comap.mp (vertex_image I).le)).symm

theorem not_vertex (p : punctured (ring I)) : p.val.asIdeal.comap (into I) ≠ origin σ := by
  intro hp
  have hle := Ideal.map_le_iff_le_comap.mpr hp.ge
  rw [vertex_image] at hle
  exact p.2 ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le p.val.isPrime.ne_top hle).symm

theorem lift_prime (x : space σ) (hx : I.toIdeal ≤ x.asHomogeneousIdeal.toIdeal) :
    ∃ p : punctured (ring I), p.val.asIdeal.comap (into I) = x.asHomogeneousIdeal.toIdeal := by
  let P := x.asHomogeneousIdeal.toIdeal
  let _ : P.IsPrime := x.isPrime
  have hp : Disjoint (↑(origin σ).primeCompl : Set (S σ)) (↑P) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁ (le_origin _ x.isPrime.ne_top h₂)
  let Q := P.map (loc σ)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ P x.isPrime hp
  have hq : Q.comap (loc σ) = P :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ x.isPrime hp
  let ψ := Ideal.Quotient.mk (ideal I)
  have hk : RingHom.ker ψ ≤ Q := by
    rw [show RingHom.ker ψ = ideal I from Ideal.mk_ker]
    exact Ideal.map_mono hx
  let p : PrimeSpectrum (ring I) := ⟨Q.map ψ,
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk⟩
  have hφ : p.asIdeal.comap (into I) = P := by
    change (Q.map ψ).comap (ψ.comp (loc σ)) = P
    rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective ψ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hk, hq]
  refine ⟨⟨p,?_⟩,hφ⟩
  intro he
  rw [he,vertex_preimage] at hφ
  apply x.not_irrelevant_le
  exact le_of_eq (HomogeneousIdeal.toIdeal_injective (irrelevant.trans hφ))

theorem range_toProj : Set.range (toProj (σ := σ) (A := ring I) (into I) (not_vertex I)) = Set.range (embedding I) := by
  ext x
  rw [mem_locus]
  constructor
  · rintro ⟨p,rfl⟩
    have hi : I.toIdeal ≤ p.val.asIdeal.comap (into I) := by
      intro g hg
      change Ideal.Quotient.mk (ideal I) (loc σ g) ∈ p.val.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg)]
      exact p.val.asIdeal.zero_mem
    exact I.isHomogeneous.toIdeal_homogeneousCore_eq_self ▸ Ideal.homogeneousCore_mono (grading σ) hi
  · intro hx
    obtain ⟨p,hp⟩ := lift_prime I x hx
    refine ⟨p,ProjectiveSpectrum.ext ?_⟩
    change Ideal.homogeneousCore (grading σ) (p.val.asIdeal.comap (into I)) = _
    rw [hp]
    exact HomogeneousIdeal.toIdeal_injective x.asHomogeneousIdeal.isHomogeneous.toIdeal_homogeneousCore_eq_self

theorem connected (hc : IsConnected (punctured (ring I))) : ConnectedSpace (locus I) := by
  have : ConnectedSpace (punctured (ring I)) := isConnected_iff_connectedSpace.mp hc
  have hi := isConnected_range (continuous_toProj (σ := σ) (A := ring I) (into I) (not_vertex I))
  rw [range_toProj,← Set.image_univ] at hi
  rw [connectedSpace_iff_univ]
  exact ⟨Set.image_nonempty.mp hi.1,
    (embedding I).isClosedEmbedding.isInducing.isPreconnected_image.mp hi.2⟩

end NcCubic.Paper.ResidualZero.Cone
