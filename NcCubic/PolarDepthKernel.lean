/- Applying rank-nullity to a family of obstruction classes. -/
module
public import NcCubic.PolarDepthInterface

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module.Finite ℂ W] {m : ℕ}

theorem family_kernel (u : Fin m → V) (hu : LinearIndependent ℂ u) (z : Fin m → W) :
    ∃ (r : ℕ) (v : Fin r → V), m ≤ finrank ℂ W + r ∧ LinearIndependent ℂ v ∧
      Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range u) ∧
      ∀ i, ∃ c : Fin m → ℂ, (∑ x, c x • z x) = 0 ∧ v i = ∑ x, c x • u x := by
  let f := Fintype.linearCombination ℂ z
  let g := Fintype.linearCombination ℂ u
  let b := Module.finBasis ℂ (LinearMap.ker f)
  have hg : Function.Injective g := by
    intro c d he
    exact funext (Fintype.linearIndependent_iffₛ.mp hu c d he)
  let h := g.comp (LinearMap.ker f).subtype
  refine ⟨finrank ℂ (LinearMap.ker f),h ∘ b,?_,b.linearIndependent.map' h
    (LinearMap.ker_eq_bot.mpr (hg.comp (Submodule.subtype_injective _))),?_,?_⟩
  · have he := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at he
    exact he.ge.trans (Nat.add_le_add_right (LinearMap.range f).finrank_le _)
  · rw [Submodule.span_le,Set.range_subset_iff]
    intro i
    change (∑ x, (b i).val x • u x) ∈ _
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  · exact fun i => ⟨(b i).val,(b i).property,rfl⟩

end NcCubic.Paper.Polar.Formal
