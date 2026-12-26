/- The Hessian at the chosen point has trivial kernel on the plane.
If the kernel met the plane, the restricted pencil would produce a
chain u, p with T(x,p) = T(u,u). Maximal rank and symmetry then give
a nonzero vector with zero square. -/
module

public import NcCubic.PaperHessianIsotropic
public import NcCubic.PaperHessianSquares

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Tensor V} {P : Submodule ℂ V} {x u : V} (hT : Cubic T)
    (hp : Plane T P) (hm : Maximal T P x) (hxu : T x u = 0)
    (hu : u ≠ 0) (huP : u ∈ P)

include hT hp hm hxu hu huP

theorem chain :
    ∃ p ∈ P, T x p = T u u ∧ T p u = 0 := by
  have h₀ : (T x).domRestrict P ⟨u,huP⟩ = 0 := hxu
  obtain ⟨⟨v,hv⟩,hv'⟩ := hm.restricted u huP _ (first _ _ h₀)
  change T x v = T u u at hv'
  obtain ⟨c,hc⟩ := multiple hT hm hxu hp huP (fun e => hu (hT.free _ e)) v hv
  refine ⟨v-c • u,P.sub_mem hv (P.smul_mem c huP),?_,?_⟩
  · rw [map_sub,map_smul,hxu,smul_zero,sub_zero,hv']
  · rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hc,sub_self]

theorem restricted_range (hx : x ≠ 0) :
    ((T x).domRestrict P).range = Submodule.span ℂ {T x x,T u u} := by
  have h₀ : (T x).domRestrict P ⟨u,huP⟩ = 0 := hxu
  have hr : finrank ℂ ((T x).domRestrict P).range ≤ 2 := by
    have : Nontrivial ((T x).domRestrict P).ker :=
      ⟨⟨⟨⟨u,huP⟩,h₀⟩,0,fun e => hu (congrArg (fun v : ((T x).domRestrict P).ker =>
        v.val.val) e)⟩⟩
    have hk : 0 < finrank ℂ ((T x).domRestrict P).ker := finrank_pos_iff.mpr this
    have hd := ((T x).domRestrict P).finrank_range_add_finrank_ker
    rw [hp.dim] at hd
    omega
  have hi := independent_squares hT hxu hx hu
  have he : ({T x x,T u u} : Set (Dual ℂ V)) = Set.range ![T x x,T u u] := by
    ext v
    simp [or_comm]
  rw [he]
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨⟨x,hm.mem⟩,rfl⟩
    · exact hm.restricted u huP _ (first _ _ h₀)
  · rw [finrank_span_eq_card hi,Fintype.card_fin]
    exact hr

theorem no_intersection : False := by
  obtain ⟨p,hpP,hxp,hpu⟩ := chain hT hp hm hxu hu huP
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,map_zero,LinearMap.zero_apply] at hxp
    exact hu (hT.free _ hxp.symm)
  let M := (T x).domRestrict P
  let N := (T (p+u)).domRestrict P
  have h₀ : M ⟨u,huP⟩ = 0 := hxu
  have h₁ : M ⟨p,hpP⟩ = N ⟨u,huP⟩ := by
    change T x p = T (p+u) u
    rw [map_add,LinearMap.add_apply,hpu,zero_add,hxp]
  have h₂ : N ⟨p,hpP⟩ = T p p := by
    change T (p+u) p = T p p
    rw [map_add,LinearMap.add_apply,hT.swap u p,hpu,add_zero]
  have h₃ : N ⟨p,hpP⟩ ∈ M.range :=
    hm.restricted _ (P.add_mem hpP huP) _ (advance _ _ (first M N h₀) h₁)
  unfold M at h₃
  rw [h₂,restricted_range hT hp hm hxu hu huP hx,Submodule.mem_span_pair] at h₃
  obtain ⟨a,b,he⟩ := h₃
  exact third_square hT hxu hx hu hxp hpu a b he

omit hxu hu huP in
theorem complementary : IsCompl P (T x).ker := by
  have hd : Disjoint P (T x).ker := by
    rw [Submodule.disjoint_def]
    intro v hv hk
    by_contra hn
    exact no_intersection hT hp hm (show T x v = 0 from hk) hn hv
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P (T x).ker
  rw [hd.eq_bot,finrank_bot,add_zero,hp.dim] at hdim
  have hc : P ⊔ (T x).ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hdim,← (T x).finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (hp.bound _ hm.mem) _
  exact ⟨hd,codisjoint_iff.mpr hc⟩

end NcCubic.Paper.HessianPlane
