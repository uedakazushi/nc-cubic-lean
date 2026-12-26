/- All cubic coefficients and a principal neighbourhood of each smooth
cubic. The neighbourhood is in the full affine coefficient space. -/
module
public import NcCubic.PaperFamilyOpen

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

abbrev Coeff (N : ℕ) := {d : Fin N →₀ ℕ // d.degree = 3}

abbrev coeffFintype (N : ℕ) : Fintype (Coeff N) := (Finsupp.finite_of_degree_eq (σ := Fin N) 3).fintype
attribute [local instance] coeffFintype

def coefficients (F : Form N A) (d : Coeff N) : A := F.coeff d.val
def ofCoeffs (c : Coeff N → A) : Form N A := ∑ d, monomial d.val (c d)

theorem ofCoeffs_homogeneous (c : Coeff N → A) : (ofCoeffs c).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ (fun d _ => isHomogeneous_monomial _ d.property)

theorem coefficients_ofCoeffs (c : Coeff N → A) : coefficients (ofCoeffs c) = c := by
  classical
  funext d
  simp [coefficients,ofCoeffs,coeff_monomial,Subtype.val_inj]

theorem ofCoeffs_coefficients {F : Form N A} (hF : F.IsHomogeneous 3) :
    ofCoeffs (coefficients F) = F := by
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree = 3
  · exact congrFun (coefficients_ofCoeffs (coefficients F)) ⟨d,hd⟩
  · rw [(ofCoeffs_homogeneous _).coeff_eq_zero hd,hF.coeff_eq_zero hd]

theorem map_ofCoeffs (f : A →+* B) (c : Coeff N → A) :
    map f (ofCoeffs c) = ofCoeffs (f ∘ c) := by
  simp only [ofCoeffs,map_sum,map_monomial,Function.comp_apply]

abbrev CoefficientRing (N : ℕ) := MvPolynomial (Coeff N) ℂ
def genericForm (N : ℕ) : Form N (CoefficientRing N) := ofCoeffs X

theorem genericForm_eval (c : Coeff N → ℂ) : map (eval c) (genericForm N) = ofCoeffs c := by
  rw [genericForm,map_ofCoeffs]
  exact congrArg ofCoeffs (funext (fun i => eval_X i))

theorem general_open (hN : 0 < N) : IsOpen (smoothLocus (genericForm N)) := by
  cases N with
  | zero => omega
  | succ n => exact smoothLocus_open (ofCoeffs_homogeneous _)

def atCoefficients (c : Coeff N → ℂ) : PrimeSpectrum (CoefficientRing N) :=
  ⟨RingHom.ker (eval c),RingHom.ker_isPrime _⟩

theorem atCoefficients_mem (c : Coeff N → ℂ) :
    atCoefficients c ∈ smoothLocus (genericForm N) ↔ HasIsolatedGradientZero (ofCoeffs c) := by
  change _ ↔ (∀ x, (∀ i, eval x (pderiv i (ofCoeffs c)) = 0) → x = 0)
  rw [← smooth_iff_isolated,← genericForm_eval,smooth_base_iff]
  let p : PrimeSpectrum ℂ := ⟨⊥,inferInstance⟩
  have he : PrimeSpectrum.comap (eval c) p = atCoefficients c := rfl
  exact ⟨fun h _ ⟨q,hq⟩ => by rwa [← hq,Subsingleton.elim q p,he],fun h => h ⟨p,he⟩⟩

theorem smooth_polynomial (hN : 0 < N) (c : Coeff N → ℂ)
    (hc : HasIsolatedGradientZero (ofCoeffs c)) :
    ∃ D : CoefficientRing N, eval c D ≠ 0 ∧
      ∀ v : Coeff N → ℂ, eval v D ≠ 0 → HasIsolatedGradientZero (ofCoeffs v) := by
  obtain ⟨_,⟨D,rfl⟩,hd,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (general_open hN) (atCoefficients c) ((atCoefficients_mem c).mpr hc)
  exact ⟨D,hd,fun v hv => (atCoefficients_mem v).mp (hsub hv)⟩

theorem smooth_polynomial_at (hN : 0 < N) {F : CubicPolynomial N}
    (hF : F.IsHomogeneous 3) (hs : HasIsolatedGradientZero F) :
    ∃ D : CoefficientRing N, eval (coefficients F) D ≠ 0 ∧
      ∀ G : CubicPolynomial N, G.IsHomogeneous 3 → eval (coefficients G) D ≠ 0 →
        HasIsolatedGradientZero G := by
  obtain ⟨D,hd,hu⟩ := smooth_polynomial hN (coefficients F) (by
    rwa [ofCoeffs_coefficients hF])
  exact ⟨D,hd,fun G hG hg => by simpa only [ofCoeffs_coefficients hG] using hu _ hg⟩

end NcCubic.Paper.Family
