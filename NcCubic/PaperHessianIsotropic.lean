/- The mixed contraction with a fixed vector in the kernel of a
maximal Hessian has image of dimension at most one. -/
module

public import NcCubic.PaperHessianMax
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem image_dim [FiniteDimensional ℂ V] (M : LinearMap.BilinForm ℂ V)
    (L : Submodule ℂ (Dual ℂ V)) (hM : finrank ℂ M.range ≤ 3) (hL : L ≤ M.range)
    (hi : ∀ u v, M u ∈ L → M v ∈ L → M u v = 0) : finrank ℂ L ≤ 1 := by
  let W := L.comap M
  have hW : W ≤ L.dualCoannihilator := by
    intro v hv
    rw [Submodule.mem_dualCoannihilator]
    intro f hf
    obtain ⟨u,rfl⟩ := hL hf
    exact hi u v hf hv
  have hk : M.ker ≤ W := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    exact Submodule.mem_comap.mpr (hu.symm ▸ L.zero_mem)
  have h₁ := (M.domRestrict W).finrank_range_add_finrank_ker
  have ha : (M.domRestrict W).range = L := by
    change (LinearMap.comp M W.subtype).range = L
    rw [range_comp,Submodule.range_subtype,show W = L.comap M from rfl,
      Submodule.map_comap_eq,inf_eq_right.mpr hL]
  rw [ha,← Submodule.finrank_map_subtype_eq W, LinearMap.BilinForm.toLin_restrict_ker_eq_inf_ker,
    inf_eq_right.mpr hk] at h₁
  have h₂ := M.finrank_range_add_finrank_ker
  have h₃ := Subspace.finrank_add_finrank_dualCoannihilator_eq L
  have h₄ := h₁.le.trans (Submodule.finrank_mono hW)
  have h₅ := (Nat.add_le_add_left h₄ (finrank ℂ L)).trans (h₃.trans h₂.symm).le
  rw [← add_assoc] at h₅
  have h₆ : finrank ℂ L + finrank ℂ L ≤ 3 := (Nat.le_of_add_le_add_right h₅).trans hM
  clear * - h₆
  omega

variable {T : Tensor V} {P : Submodule ℂ V} {x k : V} (hT : Cubic T)
    (hm : Maximal T P x) (hk : T x k = 0)

include hT hk in
theorem kernel_zero {f : Dual ℂ V} (hf : f ∈ (T x).range) : f k = 0 := by
  obtain ⟨u,rfl⟩ := hf
  rw [hT.flip,hk,LinearMap.zero_apply]

include hm hk in
theorem mixed_in_range (y : V) (hy : y ∈ P) : T y k ∈ (T x).range :=
  hm.full y hy _ (first _ _ hk)

include hT hm hk

theorem isotropic_diagonal (y u : V) (hy : y ∈ P) (hu : T x u = T y k) :
    T x u u = 0 := by
  have hr := hm.full y hy _ (advance _ _ (first _ _ hk) hu)
  rw [hu,hT.flip]
  exact kernel_zero hT hk hr

theorem isotropic (u v : V) (hu : T x u ∈ ((T k).domRestrict P).range)
    (hv : T x v ∈ ((T k).domRestrict P).range) : T x u v = 0 := by
  obtain ⟨⟨y,hy⟩,ey⟩ := hu
  obtain ⟨⟨z,hz⟩,ez⟩ := hv
  change T k y = T x u at ey
  change T k z = T x v at ez
  rw [hT.swap] at ey ez
  have h₁ := isotropic_diagonal hT hm hk y u hy ey.symm
  have h₂ := isotropic_diagonal hT hm hk z v hz ez.symm
  have h₃ := isotropic_diagonal hT hm hk (y+z) (u+v) (P.add_mem hy hz) (by
    rw [map_add,map_add,LinearMap.add_apply,ey,ez])
  simp only [map_add,LinearMap.add_apply,h₁,h₂,hT.flip x v u] at h₃
  linear_combination h₃ / 2

theorem mixed_dim [FiniteDimensional ℂ V] (hp : Plane T P) :
    finrank ℂ ((T k).domRestrict P).range ≤ 1 := by
  apply image_dim (T x) _ (hp.bound x hm.mem) _ (isotropic hT hm hk)
  rintro _ ⟨⟨y,hy⟩,rfl⟩
  change T k y ∈ _
  rw [hT.swap]
  exact mixed_in_range hm hk y hy

theorem multiple [FiniteDimensional ℂ V] (hp : Plane T P)
    {y : V} (hy : y ∈ P) (h : T y k ≠ 0) (z : V) (hz : z ∈ P) :
    ∃ c : ℂ, T z k = c • T y k := by
  by_contra! hn
  have hi : LinearIndependent ℂ ![T z k, T y k] := by
    rw [linearIndependent_fin2]
    exact ⟨h,fun c e => hn c e.symm⟩
  have hl : Submodule.span ℂ (Set.range ![T z k, T y k]) ≤ ((T k).domRestrict P).range := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨⟨z,hz⟩,hT.swap _ _⟩
    · exact ⟨⟨y,hy⟩,hT.swap _ _⟩
  have he := (Submodule.finrank_mono hl).trans (mixed_dim hT hm hk hp)
  rw [finrank_span_eq_card hi,Fintype.card_fin] at he
  omega

end NcCubic.Paper.HessianPlane
