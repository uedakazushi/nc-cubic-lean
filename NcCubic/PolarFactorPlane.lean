/- Choose a three-dimensional quotient annihilating two directions
and pull back forms of prescribed degree. -/
module
public import NcCubic.PolarFactorLine
public import NcCubic.PaperClosureLinear
public import NcCubic.PaperLogDescent
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Module
variable {N : ℕ}

theorem projection (hN : 5 ≤ N) (x y : Vec N) :
    ∃ L : Vec N →ₗ[ℂ] Vec 3, Function.Surjective L ∧ L x = 0 ∧ L y = 0 := by
  classical
  let W := Submodule.span ℂ ({x,y} : Set (Vec N))
  have hw : finrank ℂ W ≤ 2 := by
    apply le_trans (finrank_span_le_card ({x,y} : Set (Vec N)))
    by_cases h : x = y
    · simp [h]
    · simp [h]
  have hr : finrank ℂ (Vec 3) ≤ finrank ℂ (Vec N ⧸ W) := by
    have h := W.finrank_quotient_add_finrank
    rw [show finrank ℂ (Vec 3) = 3 by simp [Vec]]
    rw [show finrank ℂ (Vec N) = N by simp [Vec]] at h
    omega
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp hr
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨g.comp W.mkQ,?_,?_,?_⟩
  · intro v
    obtain ⟨w,hw⟩ := W.mkQ_surjective (i v)
    exact ⟨w,by rw [LinearMap.comp_apply,hw]; exact DFunLike.congr_fun hg v⟩
  · have hx : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (by simp))
    rw [LinearMap.comp_apply,hx,map_zero]
  · have hy : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (by simp))
    rw [LinearMap.comp_apply,hy,map_zero]

theorem along_pull (x : Vec N) (L : Vec N →ₗ[ℂ] Vec 3) (hx : L x = 0)
    {d : ℕ} {g : S 3} (hg : g.IsHomogeneous d) : Along x (Closure.pull L g) := by
  refine ⟨d,Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
  apply (Set.infinite_range_of_injective (C_injective (Fin N) ℂ)).mono
  rintro _ ⟨c,rfl⟩
  apply MvPolynomial.funext
  intro y
  rw [eval_line,Closure.eval_pull,map_add,map_smul,map_sub,hx,zero_add,sub_zero,
    Log.homogeneous_eval hg,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,map_mul,map_pow,eval_C,Closure.eval_pull]

end NcCubic.Paper.Polar.Formal
