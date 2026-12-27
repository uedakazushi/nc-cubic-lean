/- Reconstruction from a homogeneous point in a standard open,
including the tensor and its Jacobi equations. -/
module
public import NcCubic.PaperRelativePGLCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial JacobiEquations Family Family.Incidence
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (d : Coeff N)

theorem baseForm_injective : Function.Injective (baseForm (N := N) (A := A)) := by
  intro F G h
  apply Equation.ext
  rw [← ofCoeffs_coefficients F.homogeneous,← ofCoeffs_coefficients G.homogeneous]
  apply congrArg ofCoeffs
  funext e
  rw [← baseForm_X,← baseForm_X,h]

theorem pairForm_unique {x y : Framed N A} (hd : coefficients x.val.equation.form d = 1)
    (h : pairForm x = pairForm y) : x = y := by
  have he : x.val.equation = y.val.equation := baseForm_injective
    (by rw [← pairForm_baseForm,← pairForm_baseForm,h])
  refine Subtype.ext (Representative.ext he ((basis N A).equivFun.injective ?_))
  funext s
  have ht := DFunLike.congr_fun h (Ideal.Quotient.mk (ideal (jacobiIdeal N)).toIdeal (C (X (d,s))))
  rw [pairForm_mk,pairForm_mk,cone_C,cone_C,entry_X,entry_X,← he,hd,one_mul,one_mul] at ht
  exact ht

theorem pairForm_exists (r : JacobiRing N →+* A) (F : Equation N A)
    (hd : coefficients F.form d = 1)
    (h : r.comp (JacobiCoeff N).toRingHom = baseForm F) :
    ∃ x : Framed N A, x.val.equation = F ∧ pairForm x = r := by
  let q := Ideal.Quotient.mk (ideal (jacobiIdeal N)).toIdeal
  let v := r.comp q
  have hv (p : Ambient N) (hp : p ∈ (ideal (jacobiIdeal N)).toIdeal) : v p = 0 :=
    (congrArg r (Ideal.Quotient.eq_zero_iff_mem.mpr hp)).trans (map_zero _)
  have hX (e : Coeff N) : v (X e) = coefficients F.form e := by
    have hu := DFunLike.congr_fun h (X e)
    change v (MvPolynomial.map C (X e)) = _ at hu
    rwa [map_X,baseForm_X] at hu
  let P := (basis N A).equivFun.symm fun s => v (C (X (d,s)))
  let z : Representative N A := ⟨F,P⟩
  have he : v.comp C = entry z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have hu := DFunLike.congr_fun h (C a)
      change v (MvPolynomial.map C (C a)) = _ at hu
      rw [map_C,baseForm_C] at hu
      exact hu.trans (entry_C z a).symm
    · rintro ⟨e,s⟩
      have ht := hv (Incidence.equation e d s) (show _ ∈ (rankIdeal N).toIdeal ⊔
          (jacobiIdeal N).map C from Ideal.mem_sup_left (equation_mem _ _ _))
      rw [Incidence.equation,map_sub,map_mul,map_mul,hX,hX,hd,mul_one,sub_eq_zero] at ht
      rw [RingHom.comp_apply,entry_X]
      change v _ = coefficients F.form e * (basis N A).equivFun P s
      dsimp only [P]
      rw [LinearEquiv.apply_symm_apply,mul_comm]
      exact ht
  have hj : Jacobi F.form P := by
    intro t
    apply MvPolynomial.ext
    intro m
    change JacobiEquations.equation z.equation.form (ordered z.tensor) (t,m) = 0
    rw [← entry_equation,← he,RingHom.comp_apply]
    exact hv _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span
      ⟨(t,m),rfl⟩)))
  let x : Framed N A := ⟨z,hj⟩
  refine ⟨x,rfl,Ideal.Quotient.ringHom_ext ?_⟩
  change cone x = v
  apply MvPolynomial.ringHom_ext
  · intro p
    exact (cone_C x p).trans (DFunLike.congr_fun he p).symm
  · intro e
    exact (cone_X x e).trans (hX e).symm

end NcCubic.Paper.RelativePGL
