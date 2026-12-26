/- The next two steps of the maximal-rank pencil force the vanishing
of every mixed product. This proves the splitting direction without
assuming an external theorem on Hessian loci. -/
module

public import NcCubic.PaperHessianIntersection

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {T : Tensor V} {P : Submodule ℂ V} {x y k p : V} (hT : Cubic T)
    (hp : Plane T P) (hm : Maximal T P x) (hk : T x k = 0)

include hT hm hk in
theorem next_two (hy : y ∈ P) (he : T x p = T y k) :
    T y p ∈ (T x).range ∧ T y p p = 0 := by
  have h₁ := advance _ _ (first _ _ hk) he
  obtain ⟨v,hv⟩ := hm.full y hy _ h₁
  have h₂ := hm.full y hy _ (advance _ _ h₁ hv)
  refine ⟨⟨v,hv⟩,?_⟩
  rw [← hv,hT.flip x v p,he,hT.flip y k v]
  exact kernel_zero hT hk h₂

variable [FiniteDimensional ℂ V]

include hT hp hm hk in
theorem all_directions (hy : y ∈ P) (hn : T y k ≠ 0) (he : T x p = T y k)
    (z : V) (hz : z ∈ P) : T z p ∈ (T x).range ∧ T z p p = 0 := by
  obtain ⟨c,hc⟩ := multiple hT hm hk hp hy hn z hz
  by_cases hc' : c = 0
  · rw [hc',zero_smul] at hc
    have h := next_two hT hm hk (P.add_mem hz hy)
      (show T x p = T (z+y) k by rw [map_add,LinearMap.add_apply,hc,zero_add,he])
    have h' := next_two hT hm hk hy he
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,h'.2,add_zero] at h
    exact ⟨((T x).range.add_mem_iff_left h'.1).mp h.1,h.2⟩
  · have h := next_two hT hm hk hz
      (show T x (c • p) = T z k by rw [map_smul,he,hc])
    rw [map_smul,LinearMap.smul_apply,map_smul,((T x).range.smul_mem_iff hc'),
      smul_eq_zero,smul_eq_zero] at h
    exact ⟨h.1,(h.2.resolve_left hc').resolve_left hc'⟩

include hT hp hm in
theorem decompose (v : V) :
    ∃ p ∈ P, ∃ k, T x k = 0 ∧ p+k = v :=
  Submodule.mem_sup.mp (show v ∈ P ⊔ (T x).ker by
    rw [(complementary hT hp hm).sup_eq_top]
    exact Submodule.mem_top)

include hT hp hm hk in
theorem cross (y : V) (hy : y ∈ P) : T y k = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := mixed_in_range hm hk _ hy
  obtain ⟨p,hpP,k',hk',rfl⟩ := decompose hT hp hm v
  rw [map_add,hk',add_zero] at hv
  have hpp : T p p = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨u,hu,r,hr,rfl⟩ := decompose hT hp hm z
    rw [map_add,hT.flip p p u,hT.swap p u,(all_directions hT hp hm hk hy hn hv u hu).2,
      zero_add]
    exact kernel_zero hT hr (all_directions hT hp hm hk hy hn hv p hpP).1
  apply hn
  rw [← hv,hT.free _ hpp,map_zero]

include hT hp in
/-- A three-plane in the ambient rank-at-most-three locus splits
the tensor as a sum on two complementary spaces. -/
theorem split :
    ∃ K : Submodule ℂ V, IsCompl P K ∧ ∀ y ∈ P, ∀ k ∈ K, T y k = 0 := by
  obtain ⟨x,hm⟩ := maximal T P
  exact ⟨(T x).ker,complementary hT hp hm,fun y hy _ hk =>
    cross hT hp hm (LinearMap.mem_ker.mp hk) y hy⟩

end NcCubic.Paper.HessianPlane
