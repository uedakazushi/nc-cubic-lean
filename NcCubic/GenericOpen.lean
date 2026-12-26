/- A dense homogeneous principal open of smooth cubics with no
two-block incidence. All coefficients, including mixed ones, vary. -/
module
public import NcCubic.GenericProper
public import NcCubic.PaperFermatEquation
public import NcCubic.Geometry.RepresentativeUniqueness

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open MvPolynomial Geometry CubicLocus
open Family (Coeff CoefficientRing coefficients ofCoeffs)
attribute [local instance] Family.coeffFintype

variable {N m : ℕ}

theorem affine_open (hN : 0 < N) : ∃ D : CoefficientRing N, D ≠ 0 ∧
    ∀ F : CubicPolynomial N, F.IsHomogeneous 3 → eval (coefficients F) D ≠ 0 →
      HasIsolatedGradientZero F ∧ (6 ≤ N → ¬Incidence F (N-6)) := by
  obtain ⟨U,hU,hg⟩ := Family.smooth_polynomial_at hN (Fermat.homogeneous N) (Fermat.isolated N)
  have hu : U ≠ 0 := by intro h; exact hU (by rw [h,map_zero])
  by_cases h : 6 ≤ N
  · obtain ⟨V,hV,hv⟩ := proper (show N = N-6+6 by omega)
    refine ⟨U*V,mul_ne_zero hu hV,fun F hF he => ?_⟩
    rw [map_mul,mul_ne_zero_iff] at he
    exact ⟨hg _ hF he.1, fun _ h' => he.2 (hv F hF h')⟩
  · exact ⟨U,hu,fun F hF he => ⟨hg _ hF he,fun h' => (h h').elim⟩⟩

theorem scale_incidence {F : CubicPolynomial N} (h : Incidence F m) (c : ℂ) :
    Incidence (c • F) m := by
  obtain ⟨b,p,w,hp,hw,he⟩ := h
  refine ⟨b,p,w,hp,hw,?_⟩
  unfold polynomialInBasis
  rw [map_smul]
  exact Submodule.smul_mem _ _ he

theorem scale_isolated {F : CubicPolynomial N} {c : ℂ} (h : HasIsolatedGradientZero (c • F)) :
    HasIsolatedGradientZero F := by
  intro x hx
  apply h
  intro i
  rw [smul_eq_C_mul,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,hx,mul_zero]

theorem scale_coefficients (F : CubicPolynomial N) (c : ℂ) :
    coefficients (c • F) = c • coefficients F := by
  funext d
  exact coeff_smul d.val c F

theorem general (hN : 0 < N) :
    Generically 0 (fun x : Coeff N → ℂ =>
      ofCoeffs x ≠ 0 ∧ HasIsolatedGradientZero (ofCoeffs x) ∧
      ∀ D : BlockData (ofCoeffs x), D.k = 1) := by
  obtain ⟨D,hD,hd⟩ := affine_open hN
  obtain ⟨i,hi,h⟩ := nonzero_component hD
  refine generic_of_homogeneous (G := homogeneousComponent i D) (by simpa using
    (inferInstance : (⊥ : Ideal (CoefficientRing N)).IsPrime))
    (homogeneousComponent_isHomogeneous _ _) (by simpa) ?_
  intro x _ hx
  obtain ⟨c,_,hc⟩ := some_scale hi x hx
  have hg : (c • ofCoeffs x).IsHomogeneous 3 :=
    Submodule.smul_mem (homogeneousSubmodule (Fin N) ℂ 3) c (Family.ofCoeffs_homogeneous x)
  obtain ⟨hs,hb⟩ := hd _ hg (by
    rw [scale_coefficients,Family.coefficients_ofCoeffs]
    exact hc)
  have hs' := scale_isolated hs
  have hn := polynomial_ne_zero_of_isolated_gradient hN hs'
  refine ⟨fun h0 => hn ?_,hn,hs',fun B => ?_⟩
  · simp [h0,ofCoeffs]
  · have he := B.size_eq
    have hk := B.positive
    by_contra h
    have h6 : 6 ≤ N := by omega
    exact hb h6 (scale_incidence (incidence (by omega) (Family.ofCoeffs_homogeneous x)
      hs' B (by omega)) c)

end NcCubic.Paper.Generic
