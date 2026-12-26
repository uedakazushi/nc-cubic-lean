/- In a basepoint-free symmetric tensor two orthogonal nonzero
vectors have independent squares. A third square in their span
would give a basepoint if the mixed products had the indicated values. -/
module

public import NcCubic.PaperHessianMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] {T : Tensor V}
    {x u p : V} (hT : Cubic T) (hxu : T x u = 0)

include hT hxu

theorem independent_squares (hx : x ≠ 0) (hu : u ≠ 0) :
    LinearIndependent ℂ ![T x x, T u u] := by
  have hux := (hT.swap u x).trans hxu
  rw [linearIndependent_fin2]
  refine ⟨fun h => hu (hT.free u h),?_⟩
  intro c he
  change c • T u u = T x x at he
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (by decide : 0 < 2)
  have h : T (x+b • u) (x+b • u) = 0 := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hxu,hux,
      smul_zero,zero_add,add_zero,smul_smul,← sq,hb,neg_smul,he,add_neg_cancel]
  have hm := congrArg (T x) (hT.free _ h)
  rw [map_add,map_smul,hxu,smul_zero,add_zero,map_zero] at hm
  exact hx (hT.free _ hm)

theorem third_square (hx : x ≠ 0) (hu : u ≠ 0) (hxp : T x p = T u u)
    (hpu : T p u = 0) (a b : ℂ) (he : a • T x x + b • T u u = T p p) : False := by
  have hux := (hT.swap u x).trans hxu
  have hup := (hT.swap u p).trans hpu
  have hpx := (hT.swap p x).trans hxp
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by decide : 0 < 2)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-(b+2*c)) (by decide : 0 < 2)
  have h : T (p+c • x+d • u) (p+c • x+d • u) = 0 := by
    apply LinearMap.ext
    intro v
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hxu,hux,hpu,hup,
      hxp,hpx,← he,LinearMap.zero_apply,smul_eq_mul]
    linear_combination (T x x v) * hc + (T u u v) * hd
  have hm' := congrArg (T x) (hT.free _ h)
  rw [map_add,map_add,map_smul,map_smul,hxu,hxp,smul_zero,add_zero,map_zero] at hm'
  have hi := independent_squares hT hxu hx hu
  have hi' : ∀ c : ℂ, c • T u u ≠ T x x := (linearIndependent_fin2.mp hi).2
  by_cases hc' : c = 0
  · rw [hc',zero_smul,add_zero] at hm'
    exact hu (hT.free _ hm')
  · apply hi' (-c⁻¹)
    rw [eq_neg_of_add_eq_zero_left hm',neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hc']

end NcCubic.Paper.HessianPlane
