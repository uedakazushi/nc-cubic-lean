/- The smooth locus is a genuine open subscheme of projective
coefficient space, with exactly the previously described affine charts. -/
module
public import NcCubic.PaperFamilyHomogenize

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (d : Coeff N)

theorem good_of_restriction {g : CoefficientRing N} {n : ℕ}
    (hn : 0 < n) (hg : g.IsHomogeneous n) (hd : X d ∣ g)
    (hs : (PrimeSpectrum.basicOpen (restrictCoeffs d g) : Set _) ⊆ chartOpen d) :
    GoodPolynomial g := by
  let R := Localization.Away g
  let f := algebraMap (CoefficientRing N) R
  have hfg : IsUnit (f g) := IsLocalization.Away.algebraMap_isUnit g
  have hfd : IsUnit (f (X d)) := isUnit_of_dvd_unit (map_dvd f hd) hfg
  let u := hfd.unit
  have hu : f (X d) = u := hfd.unit_spec.symm
  have hpu : IsUnit (normalizedMap d f u (restrictCoeffs d g)) := by
    rw [normalize_restrict d f u hu hg]
    exact ((u⁻¹ : Rˣ).isUnit.pow n).mul hfg
  have ht : SmoothGradient (map (normalizedMap d f u) (chartForm d)) := by
    apply (smooth_base_iff _ _).mpr
    rintro _ ⟨p,rfl⟩
    apply hs
    intro h
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h hpu)
  refine ⟨n,hn,hg,?_⟩
  rw [← PrimeSpectrum.localization_away_comap_range R g,← smooth_base_iff]
  rw [normalized_form d f u hu]
  exact ht.scale u

theorem coeffIncl_smooth :
    coeffIncl d ⁻¹ᵁ smoothProjective N = smoothChart d := by
  refine le_antisymm (projective_preimage_le d) ?_
  intro x hx
  obtain ⟨_,⟨p,rfl⟩,hp,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (chart_open d) x hx
  obtain ⟨g,n,hn,hg,hd,he⟩ := homogeneous_restrict d p
  have hgood := good_of_restriction d hn hg hd (by rw [he]; exact hs)
  change coeffIncl d x ∈ smoothProjective N
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g,hgood⟩,?_⟩
  change x ∈ coeffIncl d ⁻¹ᵁ Proj.basicOpen (coeffGrading N) g
  rw [coeffIncl_preimage d hg hn,he]
  exact hp

abbrev SmoothCubics (N : ℕ) : Scheme := (smoothProjective N).toScheme

end NcCubic.Paper.Family
