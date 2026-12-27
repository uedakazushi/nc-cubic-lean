/- Two affine lifts of a projective point admit simultaneous
normalization over any common coefficient chart. -/
module
public import NcCubic.PaperRelativePGLBaseLift
public import NcCubic.PaperRelativePGLRelation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (hN : 0 < N) {T : Over Base}

theorem unit_of_chart (F : Equation N (Global T)) (d : Coeff N)
    (h : Set.range (baseClass hN F) ⊆ (coeffOpen d : Set (projective N))) :
    IsUnit (coefficients F.form d) := by
  have he : baseClass hN F ⁻¹ᵁ coeffOpen d = T.left.basicOpen (baseForm F (X d)) :=
    Proj.fromOfGlobalSections_preimage_basicOpen (coeffGrading N)
      (baseForm (A := Global T) F) _ Nat.one_pos (coeff_degree d)
  have hi : Set.range (𝟙 T.left) ⊆ (baseClass hN F ⁻¹ᵁ coeffOpen d : T.left.Opens) :=
    fun t _ => h ⟨t,rfl⟩
  rw [he] at hi
  rw [← baseForm_X F d]
  exact Charts.unit_of_mem (𝟙 T.left) hi

theorem common (d : Coeff N) {F G : Equation N (Global T)}
    (hf : InBaseChart d (baseTarget hN F)) (h : baseClass hN F = baseClass hN G) :
    ∃ u v : (Global T)ˣ, coefficients (F.scale u).form d = 1 ∧
      coefficients (G.scale v).form d = 1 := by
  unfold InBaseChart at hf
  rw [baseTarget_inc] at hf
  obtain ⟨u,hu⟩ := unit_of_chart hN F d hf
  rw [h] at hf
  obtain ⟨v,hv⟩ := unit_of_chart hN G d hf
  exact ⟨u⁻¹,v⁻¹,by rw [scale_coeff,← hu,Units.inv_mul],
    by rw [scale_coeff,← hv,Units.inv_mul]⟩

variable [IsAffine T.left]

theorem baseTarget_eq (d : Coeff N) (F G : Equation N (Global T))
    (hf : InBaseChart d (baseTarget hN F)) :
    baseTarget hN F = baseTarget hN G ↔
      localClass (zeroFrame F) = localClass (zeroFrame G) := by
  constructor
  · intro h
    have he : baseClass hN F = baseClass hN G := by rw [← baseTarget_inc,h,baseTarget_inc]
    obtain ⟨u,v,hu,hv⟩ := common hN d hf he
    rw [baseClass_scale hN F u,baseClass_scale hN G v] at he
    have hFG := base_unique hN d hu hv he
    rw [← scale_class (zeroFrame F) u,← scale_class (zeroFrame G) v]
    exact congrArg localClass (Representative.ext hFG (by simp [zeroFrame,Representative.scale]))
  · intro h
    obtain ⟨u,hu⟩ := (localClass_eq_iff _ _).mp h
    have hFG : F.scale u = G := congrArg Representative.equation hu
    apply Over.OverMorphism.ext
    rw [← cancel_mono (baseInclude N).left,baseTarget_inc,baseTarget_inc,
      baseClass_scale hN F u,hFG]

end NcCubic.Paper.RelativePGL
