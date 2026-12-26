/- The image of a linear pencil at a point of maximal rank.
An independent family stays independent in a neighbourhood of zero. -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module LinearMap Filter Topology

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (M N : U →ₗ[ℂ] V)

/-- Membership in the images away from t = 0. -/
def Images (v : V) : Prop := ∀ t : ℂ, t ≠ 0 → v ∈ (M + t • N).range

/-- The only rank property needed for the successive pencil tests. -/
def Test : Prop := ∀ v, Images M N v → v ∈ M.range

theorem advance {v : V} (h : Images M N v) {u : U} (hu : M u = v) :
    Images M N (N u) := by
  intro t ht
  obtain ⟨x,hx⟩ := h t ht
  refine ⟨t⁻¹ • (u-x),?_⟩
  rw [map_smul,map_sub,hx,LinearMap.add_apply,LinearMap.smul_apply,hu,add_sub_cancel_left,inv_smul_smul₀ ht]

theorem first {u : U} (h : M u = 0) : Images M N (N u) :=
  advance _ _ (fun _ _ => zero_mem _) h

variable [FiniteDimensional ℂ V]

theorem independent_near {ι : Type} [Finite ι] {f g : ι → V}
    (h : LinearIndependent ℂ f) :
    ∀ᶠ t : ℂ in 𝓝 0, LinearIndependent ℂ (fun i => f i + t • g i) := by
  let e := (Module.finBasis ℂ V).equivFun
  have he : LinearIndependent ℂ (e ∘ f) := h.map' e.toLinearMap e.ker
  let u : ℂ → ι → Fin (finrank ℂ V) → ℂ := fun t i => e (f i) + t • e (g i)
  have hc : Continuous u := by unfold u; fun_prop
  have h0 : u 0 = e ∘ f := by ext; simp [u]
  have ht : Tendsto u (𝓝 0) (𝓝 (e ∘ f)) := h0 ▸ hc.continuousAt (x := 0)
  filter_upwards [ht.eventually he.eventually] with t h'
  apply LinearIndependent.of_comp e.toLinearMap
  simpa only [Function.comp_def,LinearEquiv.coe_coe,map_add,map_smul,u] using h'

theorem test_of_maximal (h : ∀ t : ℂ, finrank ℂ (M + t • N).range ≤ finrank ℂ M.range) :
    Test M N := by
  classical
  intro v hv
  by_contra hn
  let b := Module.finBasis ℂ M.range
  obtain ⟨x,hx⟩ : ∃ x : Fin (finrank ℂ M.range) → U, ∀ i, M (x i) = b i :=
    Classical.axiomOfChoice fun i => (b i).property
  let f := M ∘ x
  have hi : LinearIndependent ℂ f := by
    rw [show f = M.range.subtype ∘ b by funext i; exact hx i]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hn' : v ∉ Submodule.span ℂ (Set.range f) := by
    refine fun h => hn (Submodule.span_le.mpr ?_ h)
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,rfl⟩
  let g : Option (Fin (finrank ℂ M.range)) → V := fun i => i.casesOn' 0 (N ∘ x)
  have hl := independent_near (g := g) (hi.option hn')
  obtain ⟨t,ht,ht'⟩ := ((hl.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).exists
  have hl' : Submodule.span ℂ (Set.range (fun i : Option (Fin (finrank ℂ M.range)) =>
      i.casesOn' v f + t • g i)) ≤ (M + t • N).range := by
    rw [Submodule.span_le]
    rintro _ ⟨_|i,rfl⟩
    · simpa [g] using hv t ht'
    · exact ⟨x i,rfl⟩
  have hc := (Submodule.finrank_mono hl').trans (h t)
  rw [finrank_span_eq_card ht,Fintype.card_option,Fintype.card_fin] at hc
  exact Nat.not_succ_le_self _ hc

end NcCubic.Paper.HessianPlane
