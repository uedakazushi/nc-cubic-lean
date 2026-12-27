/- Evaluation of the framed cubic in the normalized coefficient
chart and the smoothness of its class. -/
module
public import NcCubic.PaperRelativePGLClasses
public import NcCubic.PaperRelativePGLFormula
public import NcCubic.PaperRelativePGLBase

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra coeffFintype
variable {N : ℕ} (hN : 0 < N) {T : Over Base} (d : Coeff N)

def chartPoint (F : Equation N (Global T)) : T ⟶ affine (BaseRing d) :=
  (hom (BaseRing d) T).symm (pointOf d F.form)

theorem chartPoint_spec (F : Equation N (Global T)) :
    hom (BaseRing d) T (chartPoint d F) = pointOf d F.form :=
  Equiv.apply_symm_apply _ _

theorem chartPoint_equation (F : Equation N (Global T)) (hd : coefficients F.form d = 1) :
    (pointOf d F.form).toRingHom.comp (restrictCoeffs d) = baseForm F := by
  ext e
  · change pointOf d F.form (restrictCoeffs d (C e)) = baseForm F (C e)
    rw [restrictCoeffs,eval₂Hom_C,baseForm_C]
    exact (pointOf d F.form).commutes e
  · rw [RingHom.comp_apply,restrict_X,baseForm_X]
    exact ((chart_coeff d (pointOf d F.form) e).symm.trans
      (congrArg (fun p => coefficients p e) (chart_pointOf d F.homogeneous hd)))

theorem normalized_base (F : Equation N (Global T)) (hd : coefficients F.form d = 1) :
    baseClass hN F = (chartPoint d F).left ≫ coeffIncl d := by
  have hh : baseForm F (X d) = 1 := (baseForm_X F d).trans hd
  rw [left_eq,chartPoint_spec,coeffIncl_eq,Category.assoc,
    ← Category.assoc (Spec.map _),← Spec.map_comp]
  refine Charts.formula (S := T.left) (coeffGrading N) (coeff_degree d) (baseForm (A := Global T) F)
    (Charts.irrelevant (S := T.left) _ X coeff_degree _ (base_span hN F)) hh
    ((pointOf d F.form).toRingHom.comp (coeffEquiv d).toRingHom) ?_
  intro p
  exact (congrArg (pointOf d F.form) (coeffEquiv_dehom d p)).trans
    (DFunLike.congr_fun (chartPoint_equation d F hd) p)

theorem normalized_smooth [IsAffine T.left] (F : Equation N (Global T))
    (hd : coefficients F.form d = 1) : Set.range (baseClass hN F) ⊆ smoothProjective N := by
  rw [normalized_base hN d _ hd]
  have hr : Set.range (chartPoint d F).left ⊆ (smoothChart d : Set (Spec (.of (BaseRing d)))) := by
    rw [range_eq,chartPoint_spec]
    exact ((openEquiv d (Global T)).symm ⟨F,hd⟩).property
  rw [← coeffIncl_smooth d] at hr
  exact fun _ ⟨t,ht⟩ => ht ▸ hr ⟨t,rfl⟩

include hN in
theorem normalized_exists [IsLocalRing (Global T)] (F : Equation N (Global T)) :
    ∃ d : Coeff N, ∃ u : (Global T)ˣ, coefficients (F.scale u).form d = 1 := by
  obtain ⟨c,hc⟩ := F.split_coefficients hN
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum (show IsUnit (∑ t, c t * coefficients F.form t) by rw [hc]; exact isUnit_one)
  obtain ⟨u,hu⟩ := (IsUnit.mul_iff.mp hi).2
  exact ⟨i,u⁻¹,by rw [scale_coeff,← hu,Units.inv_mul]⟩

theorem base_smooth (F : Equation N (Global T)) :
    Set.range (baseClass hN F) ⊆ smoothProjective N := by
  rintro _ ⟨t,rfl⟩
  let f := atResidue T t
  let E := F.base (pull f).toRingHom
  have := residue_affine t
  have := residue_local t
  obtain ⟨i,u,hu⟩ := normalized_exists hN E
  have hs := normalized_smooth hN i _ hu
  rw [← baseClass_scale hN E u,← baseClass_natural] at hs
  obtain ⟨z,hz⟩ : t ∈ Set.range f.left := by
    change t ∈ Set.range (T.left.fromSpecResidueField t)
    rw [Scheme.range_fromSpecResidueField]
    exact rfl
  exact hs ⟨z,congrArg (baseClass hN F) hz⟩

end NcCubic.Paper.RelativePGL
