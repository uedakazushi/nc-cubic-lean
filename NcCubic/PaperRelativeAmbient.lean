/- Unprojectivized pairs.  The relative equations are the universal
Jacobi ideal over the full coefficient ring. -/
module
public import NcCubic.PaperFamilyEquation
public import NcCubic.PaperFamilyTensor
public import NcCubic.AffineClassification
public import NcCubic.PaperRelativeAllowed
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations
attribute [local instance] coeffFintype

abbrev Ambient (N : ℕ) := Parameters N (CoefficientRing N)
abbrev Space (N : ℕ) := PrimeSpectrum (Ambient N)
abbrev equations (N : ℕ) : Ideal (Ambient N) := universalIdeal (genericForm N)
abbrev flat (N : ℕ) := sumAlgEquiv ℂ (Variables N) (Coeff N)

def smooth (N : ℕ) : Set (Space N) :=
  PrimeSpectrum.comap C ⁻¹' smoothLocus (genericForm N)

def total (N : ℕ) : Set (Space N) :=
  smooth N ∩ PrimeSpectrum.zeroLocus (equations N : Set (Ambient N))

variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem smooth_open (hN : 0 < N) : IsOpen (smooth N) :=
  (general_open hN).preimage (PrimeSpectrum.continuous_comap _)

def evaluate (F : Form N A) (P : Exterior N A) : Ambient N →ₐ[ℂ] A :=
  (aeval (Sum.elim ((basis N A).equivFun P) (coefficients F))).comp (flat N).symm.toAlgHom

theorem evaluate_X (F : Form N A) (P : Exterior N A) (s : Variables N) :
    evaluate F P (X s) = (basis N A).equivFun P s := by
  simp [evaluate,flat]

theorem evaluate_C (F : Form N A) (P : Exterior N A) (d : Coeff N) :
    evaluate F P (C (X d)) = coefficients F d := by
  simp [evaluate,flat]

theorem evaluate_ext {x y : Ambient N →ₐ[ℂ] A}
    (h : ∀ s : Variables N, x (X s) = y (X s))
    (h' : ∀ d : Coeff N, x (C (X d)) = y (C (X d))) : x = y := by
  have he : x.comp (flat N).toAlgHom = y.comp (flat N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (s|d)
    · simpa only [flat,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,sumAlgEquiv_X_inl] using h s
    · simpa only [flat,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,sumAlgEquiv_X_inr] using h' d
  apply AlgHom.ext
  intro p
  obtain ⟨q,rfl⟩ := (flat N).surjective p
  exact DFunLike.congr_fun he q

theorem evaluate_base (F : Form N A) (P : Exterior N A) (f : A →ₐ[ℂ] B) :
    f.comp (evaluate F P) = evaluate (map f F) (tensorBase f P) := by
  apply evaluate_ext
  · intro s
    rw [AlgHom.comp_apply,evaluate_X,evaluate_X,tensorBase,LinearEquiv.apply_symm_apply]
    rfl
  · intro d
    rw [AlgHom.comp_apply,evaluate_C,evaluate_C,coefficients,coefficients,coeff_map]
    rfl

theorem evaluate_surjective (x : Ambient N →ₐ[ℂ] A) :
    ∃ F P, F.IsHomogeneous 3 ∧ evaluate F P = x := by
  refine ⟨ofCoeffs (fun d => x (C (X d))), (basis N A).equivFun.symm (fun s => x (X s)),
    ofCoeffs_homogeneous _,?_⟩
  apply evaluate_ext
  · intro s
    rw [evaluate_X,LinearEquiv.apply_symm_apply]
  · intro d
    rw [evaluate_C,coefficients_ofCoeffs]

variable {F : CubicPolynomial N} (P : Exterior N ℂ)
def point (F : CubicPolynomial N) (P : Exterior N ℂ) : Space N :=
  ⟨RingHom.ker (evaluate F P).toRingHom,RingHom.ker_isPrime _⟩

theorem evaluate_comp (F : CubicPolynomial N) :
    evaluate F P = ((parametersEquiv N ℂ ℂ).symm P).comp
      (mapAlgHom (aeval (coefficients F))) := by
  apply evaluate_ext
  · intro s
    simp [evaluate_X,parametersEquiv]
  · intro d
    simp [evaluate_C,parametersEquiv]

theorem point_smooth (hF : F.IsHomogeneous 3) :
    point F P ∈ smooth N ↔ HasIsolatedGradientZero F := by
  have he : PrimeSpectrum.comap C (point F P) = atCoefficients (coefficients F) := by
    apply PrimeSpectrum.ext
    ext p
    change evaluate F P (C p) = 0 ↔ eval _ p = 0
    rw [evaluate_comp,AlgHom.comp_apply,mapAlgHom_apply,map_C,parametersEquiv]
    simp
  rw [smooth,Set.mem_preimage,he,atCoefficients_mem,ofCoeffs_coefficients hF]

abbrev poisson (F : CubicPolynomial N) (P : Exterior N ℂ) :=
  SatisfiesJacobi (bracketFromCoefficients
    (contractionCoefficients F (exteriorTrivectorEquiv N P)))

theorem point_equations (hF : F.IsHomogeneous 3) :
    point F P ∈ PrimeSpectrum.zeroLocus (equations N : Set (Ambient N)) ↔ poisson F P := by
  change equations N ≤ RingHom.ker (evaluate F P).toRingHom ↔ _
  rw [evaluate_comp]
  change equations N ≤ Ideal.comap (map (eval (coefficients F)))
    (RingHom.ker ((parametersEquiv N ℂ ℂ).symm P).toRingHom) ↔ _
  rw [← Ideal.map_le_iff_le_comap,equations,← universalIdeal_map,genericForm_eval,
    ofCoeffs_coefficients hF,universalIdeal_complex_iff]

theorem point_total (hF : F.IsHomogeneous 3) :
    point F P ∈ total N ↔ HasIsolatedGradientZero F ∧ poisson F P :=
  and_congr (point_smooth P hF) (point_equations P hF)

end NcCubic.Paper.Relative
