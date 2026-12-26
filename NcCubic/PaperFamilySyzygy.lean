/- The low-degree Koszul facts over arbitrary bases. Only the
closed fibres require a field argument. -/
module
public import NcCubic.PaperFamilyColumns

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
attribute [local instance] quadFintype

variable {N : ℕ} {A : Type*} [CommRing A] (F : Equation N A)

theorem gradient_independent (x : Fin N → A)
    (hx : ∑ i, C (x i) * pderiv i F.form = 0) : x = 0 := by
  apply polynomial_kernel_of_fibres (fun i => pderiv i F.form) _ x hx
  intro I hI y hy
  let := Ideal.Quotient.field I
  apply (F.base (Ideal.Quotient.mk I)).field_gradient_independent
  simp only [base,pderiv_map]
  exact hy

theorem gradient_unique (x y : Fin N → A)
    (h : ∑ i, C (x i) * pderiv i F.form = ∑ i, C (y i) * pderiv i F.form) : x = y := by
  apply sub_eq_zero.mp
  apply F.gradient_independent
  simp only [Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,h,sub_self]

theorem quadratic_kernel (x : Slot N → A)
    (hx : evaluateColumns (columns F.form) x = 0) : x ∈ relationsSpace F.form := by
  refine polynomial_exact_of_fibres _ _ ?_ ?_ x hx
  · rintro y ⟨w,hw⟩
    rw [columns_apply,hw,relation_satisfies]
  · intro I hI y hy
    let := Ideal.Quotient.field I
    let f := Ideal.Quotient.mk I
    rw [columns_base,columns_apply] at hy
    obtain ⟨v,hv⟩ := (F.base f).field_relation (row y) (row_homogeneous y) hy
    choose w hw using fun a b => Ideal.Quotient.mk_surjective (I := I) (v a b)
    refine ⟨coordinates (relation F.form w),⟨w,
      row_coordinates _ (relation_homogeneous F.homogeneous w)⟩,?_⟩
    have he : (fun i => map f (relation F.form w i)) = relation (F.base f).form v := by
      funext i
      rw [relation_base,show (fun a b => f (w a b)) = v from funext fun a => funext (hw a)]
      rfl
    rw [coordinates_base,he,hv,coordinates_row]

theorem quadratic_syzygy (q : Fin N → Form N A) (hq : ∀ i, (q i).IsHomogeneous 2)
    (hz : ∑ i, q i * pderiv i F.form = 0) :
    ∃ w : Squares N A, relation F.form w = q := by
  obtain ⟨w,hw⟩ := F.quadratic_kernel (coordinates q) (by
    rw [columns_apply,row_coordinates q hq,hz])
  exact ⟨w,hw.symm.trans (row_coordinates q hq)⟩

end NcCubic.Paper.Family.Equation
