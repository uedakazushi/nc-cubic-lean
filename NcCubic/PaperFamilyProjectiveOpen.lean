/- Homogeneous opens in projective coefficient space. -/
module
public import NcCubic.PaperFamilyCoeffChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (d : Coeff N)

theorem coeffIncl_preimage {g : CoefficientRing N} {n : ℕ}
    (hg : g.IsHomogeneous n) (hn : 0 < n) :
    coeffIncl d ⁻¹ᵁ Proj.basicOpen (coeffGrading N) g =
      PrimeSpectrum.basicOpen (restrictCoeffs d g) := by
  have h : g ∈ coeffGrading N n := (mem_homogeneousSubmodule n g).mpr hg
  have he : Away.isLocalizationElem (coeff_degree d) h =
      DegreeOneChart.dehom _ (coeff_degree d) g := by
    rw [DegreeOneChart.dehom_of_mem _ _ h]
    unfold Away.isLocalizationElem
    congr 1
    exact pow_one g
  change (Spec.map (CommRingCat.ofHom (coeffEquiv d).toRingHom) ≫
    Proj.awayι _ _ (coeff_degree d) Nat.one_pos) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage,Proj.awayι_preimage_basicOpen _ _ _ h hn,he,← coeffEquiv_dehom d g]
  rfl

def GoodPolynomial (g : CoefficientRing N) : Prop :=
  ∃ n : ℕ, 0 < n ∧ g.IsHomogeneous n ∧
    (PrimeSpectrum.basicOpen g : Set _) ⊆ smoothLocus (genericForm N)

def smoothProjective (N : ℕ) : (projective N).Opens :=
  ⨆ g : {p : CoefficientRing N // GoodPolynomial p}, Proj.basicOpen (coeffGrading N) g.val

theorem projective_preimage_le :
    coeffIncl d ⁻¹ᵁ smoothProjective N ≤ smoothChart d := by
  intro x hx
  change coeffIncl d x ∈ smoothProjective N at hx
  obtain ⟨⟨g,n,hn,hg,hs⟩,hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  change x ∈ coeffIncl d ⁻¹ᵁ Proj.basicOpen (coeffGrading N) g at hx
  rw [coeffIncl_preimage d hg hn] at hx
  change x ∈ smoothLocus (chartForm d)
  rw [← restrict_form,smoothLocus_base]
  exact hs (show PrimeSpectrum.comap (restrictCoeffs d) x ∈ PrimeSpectrum.basicOpen g from hx)

end NcCubic.Paper.Family
