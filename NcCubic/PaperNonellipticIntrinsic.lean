/- To apply intrinsic reconstruction one must first recover the support,
not a chosen complement to the central coordinates. This works for any
normal-form basis, without assumptions on the cubic. -/
module

public import NcCubic.PaperBlocks
public import NcCubic.SupportConstruction
public import NcCubic.ExteriorComparison
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open Module SupportConstruction HessianCompatibility

section Support
variable {N k m : ℕ} {P : Trivector N}
  {b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)} (h : HasBlockTrivector P b)

def blockSpace (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)) (s : Fin k) :
    Submodule ℂ (CoordinateSpace N) :=
  Submodule.span ℂ (Set.range fun i => b (.inl (s,i)))

/-- Coordinate form convenient for arbitrary choices of basis. -/
theorem block_eval (α β γ : Covector N) (hP : HasBlockTrivector P b) :
    γ (contraction P α β) =
      ∑ s, (Matrix.of fun i j : Fin 3 => (![α,β,γ] i) (b (.inl (s,j)))).det := by
  rw [contraction_eval]
  exact hP _

include h in
theorem no_central_component (α β : Covector N) (u : Fin m) :
    b.repr (contraction P α β) (.inr u) = 0 := by
  rw [← Basis.dualBasis_apply, block_eval _ _ _ h]
  apply Finset.sum_eq_zero
  intro s _
  rw [Matrix.det_fin_three]
  simp

include h in
theorem active_mem_support (s : Fin k) (i : Fin 3) : b (.inl (s,i)) ∈ support P := by
  let α := b.dualBasis (.inl (s, ![1,2,0] i))
  let β := b.dualBasis (.inl (s, ![2,0,1] i))
  apply Submodule.subset_span
  refine ⟨(α,β), ?_⟩
  change contraction P α β = b (.inl (s,i))
  funext a
  change coordinateCovector a (contraction P α β) = _
  rw [block_eval _ _ _ h, Finset.sum_eq_single s]
  · rw [Matrix.det_fin_three]
    fin_cases i <;> simp [α,β,coordinateCovector]
  · intro t _ ht
    rw [Matrix.det_fin_three]
    simp [α, ht]
  · simp

include h in
theorem support_eq : support P =
    Submodule.span ℂ (Set.range fun j : Fin k × Fin 3 => b (.inl j)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨α,β⟩,rfl⟩
    change contraction P α β ∈ _
    rw [← b.sum_repr (contraction P α β)]
    apply Submodule.sum_mem
    rintro (j | u) _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
    · rw [no_central_component h, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,i⟩,rfl⟩
    exact active_mem_support h s i

def supportBasis (hP : HasBlockTrivector P b) : Basis (Fin k × Fin 3) ℂ (support P) :=
  (Basis.span (b.linearIndependent.comp Sum.inl Sum.inl_injective)).map
    (LinearEquiv.ofEq _ _ (support_eq hP).symm)

@[simp] theorem supportBasis_apply (hP : HasBlockTrivector P b) (j : Fin k × Fin 3) :
    (supportBasis hP j : CoordinateSpace N) = b (.inl j) := by
  simp [supportBasis, Basis.map_apply, Basis.span_apply]

theorem support_rank (hP : HasBlockTrivector P b) :
    finrank ℂ (support P) = k * 3 := by
  rw [Module.finrank_eq_card_basis (supportBasis hP)]
  simp

def supportTensor (hP : HasBlockTrivector P b) : ⋀[ℂ]^3 (support P) :=
  Blocks.weighted (supportBasis hP) (fun _ => 1)

theorem map_supportTensor (hP : HasBlockTrivector P b) :
    exteriorPower.map 3 (support P).subtype (supportTensor hP) =
      (exteriorTrivectorEquiv N).symm P := by
  rw [(hasBlockTrivector_iff_exterior _ _).mp hP]
  simp [supportTensor, Blocks.weighted, exteriorPower.map_apply_ιMulti, Function.comp_def]

theorem recover_ambient [NeZero k] (hP : HasBlockTrivector P b) :
    Submodule.map (support P).subtype '' Blocks.recovered (supportTensor hP) =
      Set.range (blockSpace b) := by
  rw [supportTensor, Blocks.recovered_eq _ _ (fun _ => one_ne_zero), ← Set.range_comp]
  apply congrArg Set.range
  funext s
  simp only [Function.comp_apply, Blocks.block, blockSpace, Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- Any two adapted bases give the same unordered subspaces in the
original ambient vector space, even if they use different complements. -/
theorem intrinsic [NeZero k] (hP : HasBlockTrivector P b) {k' m' : ℕ}
    {b' : Basis (BlockIndex k' m') ℂ (CoordinateSpace N)} (hP' : HasBlockTrivector P b') :
    k = k' ∧ Set.range (blockSpace b) = Set.range (blockSpace b') := by
  have hk := (support_rank hP).symm.trans (support_rank hP')
  have he : k = k' := by omega
  subst k'
  have ht : supportTensor hP = supportTensor hP' :=
    exteriorPower.map_injective_field (support P).subtype_injective
      ((map_supportTensor hP).trans (map_supportTensor hP').symm)
  rw [← recover_ambient hP, ← recover_ambient hP', ht]
  exact ⟨rfl,rfl⟩

end Support

end NcCubic.Paper.Nonelliptic
