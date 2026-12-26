/- The product of the three Artin rings on the u₁ ≠ 0 chart, with
xᵢ/u₁ going to the ith square-zero generator and u₂/u₁ to the chosen root. -/
module
public import NcCubic.PaperThreefoldRoots
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open FermatThickening MvPolynomial AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev T := Transverse ℂ (Active 1)
abbrev thick := Transverse Base (Active 1)
abbrev Z := onX 1 2
abbrev localChart := centralChart Z 0
abbrev R := ChartRing Z 0

def project (r : Root) : thick →+* T := by
  let h := (Ideal.Quotient.mk (squares ℂ (Active 1))).comp (MvPolynomial.map (specialize r))
  have he : squares Base (Active 1) ≤ RingHom.ker h := by
    rw [squares,Ideal.span_le,Set.range_subset_iff]
    intro i
    apply RingHom.mem_ker.mpr
    unfold h
    rw [RingHom.comp_apply,map_pow,map_X,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  exact Ideal.Quotient.lift _ h fun _ hp => RingHom.mem_ker.mp (he hp)

theorem project_mk (r : Root) (p : MvPolynomial (Active 1) Base) :
    project r (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.map (specialize r) p) :=
  rfl

def productIso : thick ≃+* (Root → T) := by
  classical
  apply RingEquiv.ofBijective (RingHom.pi project)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem,squarefree_coeff_criterion]
    intro e
    apply centerIso.injective
    rw [map_zero]
    funext r
    have he : project r (Ideal.Quotient.mk _ p) = 0 := congrFun hb r
    rw [project_mk,Ideal.Quotient.eq_zero_iff_mem,squarefree_coeff_criterion] at he
    exact (coeff_map _ _ _).symm.trans (he e)
  · intro b
    choose p hp using fun r => Ideal.Quotient.mk_surjective (b r)
    let a := fun e => centerIso.symm (fun r => (p r).coeff (exponent e))
    refine ⟨Ideal.Quotient.mk _ (expandSquarefree a),?_⟩
    funext r
    change project r (Ideal.Quotient.mk _ (expandSquarefree a)) = b r
    rw [project_mk,← hp r,Ideal.Quotient.eq,squarefree_coeff_criterion]
    intro e
    rw [coeff_sub,coeff_map,coeff_expand,sub_eq_zero]
    exact congrFun (centerIso.apply_symm_apply _) r

def chartIso : R ≃+* (Root → T) :=
  (chartSplit Z J 0 (onX_ideal 1 2)).trans productIso

theorem chart_active (i : Active 1) (r : Root) :
    chartIso (dehom Z 0 (X (.inl i))) r = Ideal.Quotient.mk _ (X i) := by
  rw [chartIso,RingEquiv.trans_apply,chartSplit_dehom,splitAt_active]
  exact (project_mk r (X i)).trans (by rw [map_X])

theorem chart_passive (j : Fin 2) (r : Root) :
    chartIso (dehom Z 0 (X (.inr j))) r = Ideal.Quotient.mk _ (C (![1,r.val] j)) := by
  rw [chartIso,RingEquiv.trans_apply,chartSplit_dehom,splitAt_central]
  exact (project_mk r (C (q (X j)))).trans (by rw [map_C,specialize_q,eval_X])

theorem covers : localChart = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨j,hj⟩ := central_cover Z (by rw [Z,onX_ideal]; exact le_sup_left) x
  fin_cases j
  · exact hj
  have hm : coordinate Z (.inr 0)^3 + coordinate Z (.inr 1)^3 = 0 := by
    have he : liftCenter 1 (centralEquation 2) ∈ Z.toIdeal := by
      rw [Z,onX_ideal,Ideal.map_span,Set.image_singleton]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    simpa [liftCenter,centralEquation,Fin.sum_univ_two,coordinate] using
      Ideal.Quotient.eq_zero_iff_mem.mpr he
  apply (Proj.mem_basicOpen _ _ _).mpr
  intro h0
  apply (Proj.mem_basicOpen _ _ _).mp hj
  apply x.isPrime.mem_of_pow_mem 3
  change coordinate Z (.inr 1)^3 ∈ x.asHomogeneousIdeal.toIdeal
  rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hm)]
  exact x.asHomogeneousIdeal.toIdeal.neg_mem (Ideal.pow_mem_of_mem _ h0 3 (by decide))

end NcCubic.Paper.Threefold
