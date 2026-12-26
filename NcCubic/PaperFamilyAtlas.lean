/- Standard affine charts of the projective space of cubic equations.
The smooth open on each chart and its functor of points. -/
module
public import NcCubic.PaperFamilyTransition

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
attribute [local instance] coeffFintype

variable {N : ℕ} (d : Coeff N)

abbrev Other := {e : Coeff N // e ≠ d}
abbrev BaseRing := MvPolynomial (Other d) ℂ

def chartCoordinates (e : Coeff N) : BaseRing d :=
  if h : e = d then 1 else X ⟨e,h⟩

def chartForm : Form N (BaseRing d) := ofCoeffs (chartCoordinates d)
def chartOpen : Set (PrimeSpectrum (BaseRing d)) := smoothLocus (chartForm d)

theorem chart_homogeneous : (chartForm d).IsHomogeneous 3 := ofCoeffs_homogeneous _

theorem chart_open : IsOpen (chartOpen d) := by
  cases N with
  | zero =>
    have h := d.property
    rw [Finsupp.degree_eq_sum] at h
    simp at h
  | succ n => exact smoothLocus_open (chart_homogeneous _)

section Values
variable {A : Type*} [CommRing A] [Algebra ℂ A]

abbrev chartValue (f : BaseRing d →ₐ[ℂ] A) := map f.toRingHom (chartForm d)

theorem chart_coeff (f : BaseRing d →ₐ[ℂ] A) (e : Coeff N) :
    coefficients (chartValue d f) e = f (chartCoordinates d e) := by
  rw [chartValue,chartForm,map_ofCoeffs,coefficients_ofCoeffs]
  rfl

theorem chart_normalized (f : BaseRing d →ₐ[ℂ] A) : coefficients (chartValue d f) d = 1 := by
  rw [chart_coeff]
  simp [chartCoordinates]

theorem chart_other (f : BaseRing d →ₐ[ℂ] A) (e : Other d) :
    coefficients (chartValue d f) e.val = f (X e) := by
  rw [chart_coeff]
  simp [chartCoordinates,e.property]

def pointOf (F : Form N A) : BaseRing d →ₐ[ℂ] A := aeval fun e => coefficients F e.val

theorem pointOf_chart (f : BaseRing d →ₐ[ℂ] A) : pointOf d (chartValue d f) = f := by
  apply MvPolynomial.algHom_ext
  intro e
  rw [pointOf,aeval_X,chart_other]

theorem chart_pointOf {F : Form N A} (hF : F.IsHomogeneous 3) (hd : coefficients F d = 1) :
    chartValue d (pointOf d F) = F := by
  rw [chartValue,chartForm,map_ofCoeffs]
  suffices he : (pointOf d F).toRingHom ∘ chartCoordinates d = coefficients F by
    rw [he,ofCoeffs_coefficients hF]
  funext e
  change pointOf d F (chartCoordinates d e) = _
  by_cases h : e = d
  · subst e
    simp [chartCoordinates,hd]
  · simp only [chartCoordinates,dite_eq_right h,pointOf,aeval_X]

end Values

section Smooth
variable (A : Type) [CommRing A] [Algebra ℂ A]

abbrev OpenPoint := {f : BaseRing d →ₐ[ℂ] A //
  Set.range (PrimeSpectrum.comap f.toRingHom) ⊆ chartOpen d}
abbrev Normalized := {F : Equation N A // coefficients F.form d = 1}

def openEquiv : OpenPoint d A ≃ Normalized d A where
  toFun f :=
    ⟨⟨chartValue d f.val,(chart_homogeneous d).map f.val.toRingHom,
      (smooth_base_iff f.val.toRingHom _).mpr f.property⟩,chart_normalized d f.val⟩
  invFun F := ⟨pointOf d F.val.form,(smooth_base_iff _ (chartForm d)).mp (by
    change SmoothGradient (chartValue d _)
    rw [chart_pointOf d F.val.homogeneous F.property]
    exact F.val.smooth)⟩
  left_inv _ := Subtype.ext (pointOf_chart d _)
  right_inv F := Subtype.ext (Equation.ext (chart_pointOf d F.val.homogeneous F.property))

end Smooth
end NcCubic.Paper.Family
