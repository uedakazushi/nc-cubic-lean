/- A normal derivative on a standard chart continues to divide on every
affine subopen, in particular on intersections of standard charts. -/
module
public import NcCubic.LiftingProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry Geometry ProjectiveCoordinateDerivatives
attribute [local instance] alg
variable {n : ℕ}

theorem chart_domain (j : Fin (n+1)) : IsDomain Γ(P n,coordinateOpen j) :=
  Function.Injective.isDomain (ambientSectionsChartAlgEquiv j).symm (ambientSectionsChartAlgEquiv j).symm.injective

theorem res_mem {X : Scheme} {I : X.IdealSheafData} {U V : X.affineOpens}
    (h : V.1 ≤ U.1) {a : Γ(X,U.1)} (ha : a ∈ I.ideal U) :
    res h a ∈ I.ideal V := I.ideal_le_comap_ideal h ha

theorem subopen_divide (I : (P n).IdealSheafData) (j : Fin (n+1))
    {F : Γ(P n,coordinateOpen j)} (hn : F ≠ 0) (hf : F ∈ I.ideal (aff j))
    [Algebra.FormallySmooth ℂ (Γ(P n,coordinateOpen j) ⧸ Ideal.span {F})]
    (V : (P n).affineOpens) (h : V.1 ≤ coordinateOpen j)
    {x : Γ(P n,V.1)} {q : ℕ} :
    res h F * x ∈ (I.ideal V)^(q+1) ↔ x ∈ (I.ideal V)^q := by
  have := chart_domain j
  obtain ⟨c,hc⟩ := normal_combination (coordinates j) hn
  let D : Derivation ℂ Γ(P n,V.1) Γ(P n,V.1) :=
    ∑ l : Fin n, res h (c l) • opD j (j.succAbove l) V.1
  have hd : res h ((coordinates j).combination c F) = D (res h F) := by
    rw [Frame.combination_apply,map_sum]
    change _ = ((∑ l : Fin n, res h (c l) • opD j (j.succAbove l) V.1 :
      Derivation ℂ Γ(P n,V.1) Γ(P n,V.1)) : Γ(P n,V.1) →ₗ[ℂ] Γ(P n,V.1)) _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul]
    exact congrArg (res h (c l) * ·) (res_opD j (j.succAbove l) h F)
  refine divide_of_normal D ?_ (res_mem (U := aff j) h hf)
  have h' := res_mem (U := aff j) (V := V) (I := I) h
    ((Ideal.span_singleton_le_iff_mem _).mpr hf hc)
  rwa [map_sub,map_one,hd] at h'

end NcCubic.Paper.Lifting
