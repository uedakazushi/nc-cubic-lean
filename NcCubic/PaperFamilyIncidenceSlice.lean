/- Dehomogenization of the incidence equations, with arbitrary further
equations in the affine matrix coordinates. -/
module
public import NcCubic.PaperFamilyIncidence

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (J : Ideal (MatrixRing N)) (d : Coeff N)

abbrev sliceIdeal : Ideal (Ambient N) := (ideal J).toIdeal ⊔ Ideal.span {X d - 1}
abbrev slice := Ambient N ⧸ sliceIdeal J d
abbrev mk := Ideal.Quotient.mk (sliceIdeal J d)

theorem mk_self : mk J d (X d) = 1 := by
  rw [← (mk J d).map_one,Ideal.Quotient.eq]
  exact (le_sup_right : Ideal.span {X d - 1} ≤ sliceIdeal J d) (Ideal.subset_span rfl)

theorem mk_equation (e : Coeff N) (s : Variables N) :
    mk J d (C (X (e,s))) = mk J d (X e) * mk J d (C (X (d,s))) := by
  have he : mk J d (equation e d s) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply le_sup_left (a := (ideal J).toIdeal)
    rw [ideal_eq]
    exact (le_sup_left : (rankIdeal N).toIdeal ≤ _ ⊔ J.map C) (equation_mem e d s)
  rw [equation,mul_comm (C (X (d,s))) (X e),map_sub,map_mul,map_mul,mk_self,mul_one,sub_eq_zero] at he
  exact he

theorem mk_put (e : Coeff N) :
    mk J d (putCoeffs d (chartCoordinates d e)) = mk J d (X e) := by
  by_cases h : e = d
  · subst e
    simp [chartCoordinates,mk_self]
  · simp [chartCoordinates,h,putCoeffs]

theorem mk_insert_restrict :
    (mk J d).comp ((insert d).comp (restrict d)) = mk J d := by
  ext e
  · simp [insert,putCoeffs,restrict,matrixEval]
  · obtain ⟨e,s⟩ := e
    simp only [RingHom.comp_apply,restrict_C,matrixEval_X,insert,map_mul,eval₂Hom_C,
      eval₂Hom_X',mk_put,mk_equation J d e s]
  · simp only [RingHom.comp_apply,restrict_X,insert,eval₂Hom_C,mk_put]

theorem restrict_le : sliceIdeal J d ≤ Ideal.comap (restrict d) (J.map (matrixEval d)) := by
  rw [sliceIdeal,ideal_eq,sup_le_iff,sup_le_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [Ideal.mem_comap,RingHom.mem_ker.mp (restrict_rank d hx)]
    exact Ideal.zero_mem _
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap,Ideal.mem_comap,restrict_C]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,restrict_X,map_one]
    simp [chartCoordinates]

theorem insert_le : J.map (matrixEval d) ≤ Ideal.comap (insert d) (sliceIdeal J d) := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap,Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,← restrict_C]
  change (mk J d).comp ((insert d).comp (restrict d)) (C p) = 0
  rw [mk_insert_restrict,Ideal.Quotient.eq_zero_iff_mem]
  have ht : J.map C ≤ sliceIdeal J d := by rw [sliceIdeal,ideal_eq]; exact le_sup_right.trans le_sup_left
  exact ht (Ideal.mem_map_of_mem _ hp)

def sliceEquiv : slice J d ≃+* LocalRing d ⧸ J.map (matrixEval d) where
  toFun := Ideal.quotientMap _ (restrict d) (restrict_le J d)
  invFun := Ideal.quotientMap _ (insert d) (insert_le J d)
  left_inv x := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (mk_insert_restrict J d) p
  right_inv x := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (restrict_insert d) p)
  map_mul' := map_mul _
  map_add' := map_add _

theorem sliceEquiv_mk (p : Ambient N) :
    sliceEquiv J d (mk J d p) = Ideal.Quotient.mk _ (restrict d p) := rfl

end NcCubic.Paper.Family.Incidence
