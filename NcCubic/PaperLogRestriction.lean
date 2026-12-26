/- The restricted form and adjunction on the projective tangent space.
The normal coordinate dF itself transforms by the weight-three transition. -/
module
public import NcCubic.PaperLogAdjunction
public import NcCubic.PaperLogProjectiveVolume

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {k m : ℕ}

theorem normal_exists {F : Poly k m}
    (h : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
    (x : Space k m) (hx : x ≠ 0) : ∃ z, differential F x z = 1 := by
  apply LinearMap.surjective _ 1
  intro hz
  have hh : (fun i => eval x (pderiv i F)) = 0 := (dotProductEquiv ℂ _).map_eq_zero_iff.mp hz
  exact hx (h x (congrFun hh))

theorem normal_transition {F : Poly k m} (hF : F.IsHomogeneous 3)
    (x : Space k m) (hx : eval x F = 0) (j : BlockIndex k m) (v : Space k m) :
    differential F (normalize j x) (changeTangent j x v) =
      ((x j)⁻¹)^3 * differential F x v := by
  have hz : differential F ((x j)⁻¹ • x) x = 0 := by
    simp only [differential_apply,homogeneous_eval hF.pderiv, mul_assoc, ← Finset.mul_sum]
    rw [← differential_apply, differential_euler hF, hx, mul_zero, mul_zero]
  rw [normalize, changeTangent, map_sub,differential_smul hF,map_smul,hz,smul_zero,sub_zero]

def tangentClass (F : Poly k m) (x v : Space k m) (hv : differential F x v = 0) : tangent F x :=
  ⟨(ℂ ∙ x).mkQ v, v,hv,rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I]

theorem onCubic_apply (F : Poly k m) (p : Unit ⊕ I → Poly k m) (x : Space k m)
    (v : I → Space k m) (hv : ∀ i, differential F x (v i) = 0) :
    onCubic F (quotientForm p) x (fun i => tangentClass F x (v i) (hv i)) =
      contracted p x v := quotientForm_apply p x v

theorem cubic_volume {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (e : Unit ⊕ I ≃ Base k m)
    (x : Space (k+1) m) (hx : eval x F = 0) (v : I → Space (k+1) m)
    (hv : ∀ i, differential F x (v i) = 0) (z : Space (k+1) m) (L : Lift x)
    (hL : Function.RightInverse L (ℂ ∙ x).mkQ) :
    contractVolume (appendNormal (cons x v ∘ e.symm) z) (ExteriorAlgebra.map L
      (ExteriorAlgebra.map (tangent F x).subtype ((bivector (restrictedPair F x))^(k+1)))) =
      ((k+1).factorial : ℂ) * onCubic F (quotientForm (truncated f ∘ e)) x
        (fun i => tangentClass F x (v i) (hv i)) * differential F x z := by
  have hr : ∃ i, appendNormal (cons x v ∘ e.symm) z i = x :=
    ⟨lastBlock k m (.inl (e (.inl ()))),by simp [appendNormal]⟩
  have hw : ∀ i, differential F x ((cons x v ∘ e.symm) i) = 0 := by
    intro i
    rw [Function.comp_apply]
    cases e.symm i <;> simp [hv,differential_euler hF,hx]
  rw [map_pow (ExteriorAlgebra.map (tangent F x).subtype),restricted_bivector,
    volume_lift hsum x _ hr L hL,dWedge_normal hsum x _ z hw, onCubic_apply,
    contracted,insertFirst_apply,dWedge_reindex,mul_assoc]

theorem twisted_system {f : Potentials k m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (e : Unit ⊕ I ≃ Base k m) :
    Twisted (3*k+m) (quotientForm (system f ∘ e)) := by
  have h := twisted_of_homogeneous (p := system f ∘ e) (d := weight ∘ e)
    (fun i => weight_system hf (e i))
  simpa only [Function.comp_def,Equiv.sum_comp e,weight_sum] using h

theorem twisted_truncated {f : Potentials (k+1) m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (e : Unit ⊕ I ≃ Base k m) :
    Twisted (3*(k+1)+m-3) (quotientForm (truncated f ∘ e)) := by
  rw [show 3*(k+1)+m-3 = 3*k+m by omega]
  have h := twisted_of_homogeneous (p := truncated f ∘ e) (d := weight ∘ e)
    (fun i => weight_truncated hf (e i))
  simpa only [Function.comp_def,Equiv.sum_comp e,weight_sum] using h

end NcCubic.Paper.Log
