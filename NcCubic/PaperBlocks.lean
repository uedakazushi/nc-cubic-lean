/- Intrinsic reconstruction of a sum of three-dimensional volume tensors. -/
module

public import NcCubic.PaperBlocksSquare
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section
noncomputable section

namespace NcCubic.Paper
open Module exteriorPower MvPolynomial

namespace Blocks

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- For a nonzero point of D, this cuts out its unique linear component
in D. It refers only to the original tensor. -/
def samePiece (P : ⋀[ℂ]^3 W) (α : Dual ℂ W) : Set (Dual ℂ W) :=
  {β | vanishes P β ∧ vanishes P (α + β)}

/-- The annihilator of all the other components. -/
def recover (P : ⋀[ℂ]^3 W) (α : Dual ℂ W) : Submodule ℂ W where
  carrier := {x | ∀ β : Dual ℂ W, vanishes P β → ¬ vanishes P (α + β) → β x = 0}
  add_mem' := by
    intro x y hx hy β h h'
    rw [map_add, hx β h h', hy β h h', add_zero]
  zero_mem' := by intro β _ _; exact map_zero β
  smul_mem' := by
    intro c x hx β h h'
    rw [map_smul, hx β h h', smul_zero]

def recovered (P : ⋀[ℂ]^3 W) : Set (Submodule ℂ W) :=
  {T | ∃ α : Dual ℂ W, α ≠ 0 ∧ vanishes P α ∧ T = recover P α}

variable {ι : Type*} (e : Basis (ι × Fin 3) ℂ W)

def block (s : ι) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun i => e (s,i))

theorem nonzero_coord {s : ι} {α : Dual ℂ W} (hα : α ∈ dualPlane e s)
    (hn : α ≠ 0) : ∃ i, α (e (s,i)) ≠ 0 := by
  by_contra! h
  apply hn
  apply e.ext
  rintro ⟨t,i⟩
  by_cases ht : t = s
  · subst t
    exact h i
  · exact hα t ht i

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : ι → ℂ)

theorem samePiece_eq (hw : ∀ s, w s ≠ 0) {s : ι} {α : Dual ℂ W}
    (hα : α ∈ dualPlane e s) (hn : α ≠ 0) :
    samePiece (weighted e w) α = (dualPlane e s : Set (Dual ℂ W)) := by
  ext β
  constructor
  · rintro ⟨hβ, hγ⟩
    obtain ⟨t, ht⟩ := (vanishes_iff e w hw β).mp hβ
    obtain ⟨u, hu⟩ := (vanishes_iff e w hw (α+β)).mp hγ
    by_cases he : t = s
    · subst t
      exact ht
    by_cases he' : u = s
    · subst u
      simpa using (dualPlane e s).sub_mem hu hα
    obtain ⟨i, hi⟩ := nonzero_coord e hα hn
    have heq := hu s (Ne.symm he') i
    rw [LinearMap.add_apply, ht s (Ne.symm he) i, add_zero] at heq
    exact (hi heq).elim
  · intro hβ
    exact ⟨vanishes_of_mem_plane e w s β hβ,
      vanishes_of_mem_plane e w s (α + β) ((dualPlane e s).add_mem hα hβ)⟩

theorem recover_eq (hw : ∀ s, w s ≠ 0) {s : ι} {α : Dual ℂ W}
    (hα : α ∈ dualPlane e s) (hn : α ≠ 0) :
    recover (weighted e w) α = block e s := by
  have hs := samePiece_eq e w hw hα hn
  apply le_antisymm
  · intro x hx
    rw [← e.sum_repr x]
    apply Submodule.sum_mem
    rintro ⟨t,i⟩ _
    by_cases ht : t = s
    · subst t
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv := vanishes_of_mem_plane e w t _ (basis_mem_dualPlane e t i)
    have hne : ¬ vanishes (weighted e w) (α + e.dualBasis (t,i)) := by
      intro h
      have hm : e.dualBasis (t,i) ∈ samePiece (weighted e w) α := ⟨hv, h⟩
      rw [hs] at hm
      have h0 := hm t ht i
      simp at h0
    have hz := hx _ hv hne
    rw [Basis.dualBasis_apply] at hz
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    intro β hβ hnot
    obtain ⟨t, ht⟩ := (vanishes_iff e w hw β).mp hβ
    by_cases he : s = t
    · subst t
      exact (hnot (vanishes_of_mem_plane e w _ _ ((dualPlane e s).add_mem hα ht))).elim
    · exact ht s he i

theorem recovered_eq (hw : ∀ s, w s ≠ 0) :
    recovered (weighted e w) = Set.range (block e) := by
  ext T
  constructor
  · rintro ⟨α,hn,hα,rfl⟩
    obtain ⟨s,hs⟩ := (vanishes_iff e w hw α).mp hα
    exact ⟨s, (recover_eq e w hw hs hn).symm⟩
  · rintro ⟨s,rfl⟩
    have hα := basis_mem_dualPlane e s 0
    have hn := e.dualBasis.ne_zero (s,0)
    exact ⟨_, hn, vanishes_of_mem_plane e w s _ hα, (recover_eq e w hw hα hn).symm⟩

section Internal

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero top exterior tensor has a nonzero scalar coefficient in
every basis of a three-dimensional vector space. -/
theorem top_volume [FiniteDimensional ℂ V] (b : Basis (Fin 3) ℂ V)
    (Q : ⋀[ℂ]^3 V) (hQ : Q ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • ιMulti ℂ 3 b = Q := by
  have h : ιMulti ℂ 3 b ≠ 0 := by
    intro hz
    have ht := pairingDual_ιMulti_ιMulti (R := ℂ) b.dualBasis b
    have he : Matrix.of (fun i j : Fin 3 => b.dualBasis j (b i)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Basis.dualBasis_apply_self, Matrix.one_apply]
    rw [he, Matrix.det_one, hz, map_zero] at ht
    exact zero_ne_one ht
  have hr : finrank ℂ (⋀[ℂ]^3 V) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact Nat.choose_self _
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h).mp hr Q
  refine ⟨c, ?_, hc⟩
  intro h0
  rw [h0, zero_smul] at hc
  exact hQ hc.symm

variable {κ : Type*} [DecidableEq κ] {A : κ → Submodule ℂ V}
    (hA : DirectSum.IsInternal A) (b : ∀ s, Basis (Fin 3) ℂ (A s))

/-- The coordinates given by *any* choice of bases of the summands. -/
def collect : Basis (κ × Fin 3) ℂ V :=
  (hA.collectedBasis b).reindex (Equiv.sigmaEquivProd κ (Fin 3))

@[simp] theorem collect_apply (s : κ) (i : Fin 3) :
    collect hA b (s,i) = (b s i : V) := by
  rw [collect, Basis.coe_reindex, DirectSum.IsInternal.collectedBasis_coe]
  rfl

theorem block_collect (s : κ) : block (collect hA b) s = A s := by
  have ht := Submodule.map_span (A s).subtype (Set.range (b s))
  rw [Basis.span_eq, Submodule.map_subtype_top, ← Set.range_comp] at ht
  simpa only [block, collect_apply, Function.comp_def, Submodule.subtype_apply] using ht.symm

/-- The dual planes are exactly the annihilators of the other summands. -/
theorem dualPlane_collect (s : κ) :
    dualPlane (collect hA b) s = (⨆ t, ⨆ _ : t ≠ s, A t).dualAnnihilator := by
  ext α
  rw [mem_dualPlane, Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    suffices (⨆ t, ⨆ _ : t ≠ s, A t) ≤ LinearMap.ker α from fun _ hx => this hx
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rw [← block_collect hA b t]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h t ht i
  · intro h t ht i
    apply h
    apply Submodule.mem_iSup_of_mem t
    apply Submodule.mem_iSup_of_mem ht
    rw [collect_apply]
    exact (b t i).property

variable [Fintype κ] [FiniteDimensional ℂ V]

def total (Q : ∀ s, ⋀[ℂ]^3 (A s)) : ⋀[ℂ]^3 V :=
  ∑ s, exteriorPower.map 3 (A s).subtype (Q s)

theorem total_weighted (Q : ∀ s, ⋀[ℂ]^3 (A s)) (hn : ∀ s, Q s ≠ 0) :
    ∃ c : κ → ℂ, (∀ s, c s ≠ 0) ∧ total Q = weighted (collect hA b) c := by
  choose c hc he using fun s => top_volume (b s) (Q s) (hn s)
  refine ⟨c,hc,Finset.sum_congr rfl ?_⟩
  intro s _
  rw [← he s, map_smul, exteriorPower.map_apply_ιMulti]
  simp only [collect_apply, Function.comp_def, Submodule.subtype_apply]

end Internal

section Result

variable {V κ : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype κ] [DecidableEq κ] {A : κ → Submodule ℂ V}
    (hA : DirectSum.IsInternal A) (Q : ∀ s, ⋀[ℂ]^3 (A s))

include hA in
/-- No number of blocks or basis is provided to the reconstruction. -/
theorem recovered_total (hd : ∀ s, finrank ℂ (A s) = 3) (hn : ∀ s, Q s ≠ 0) :
    recovered (total Q) = Set.range A := by
  let b := fun s => finBasisOfFinrankEq ℂ (A s) (hd s)
  cases isEmpty_or_nonempty κ with
  | inl he =>
    ext T
    constructor
    · rintro ⟨α,hα,_⟩
      exact (hα ((collect hA b).ext (fun i => isEmptyElim i.1))).elim
    · rintro ⟨s,_⟩
      exact isEmptyElim s
  | inr h =>
    obtain ⟨c,hc,he⟩ := total_weighted hA b Q hn
    rw [he, recovered_eq _ _ hc, show block (collect hA b) = A from funext (block_collect hA b)]

omit [Fintype κ] in
theorem planeIdeal_injective : Function.Injective (planeIdeal (ι := κ)) := by
  intro s t h
  by_contra hn
  exact planeIdeal_incomparable hn h.le

/-- In any bases for the summands the scheme has the indicated ideal,
coordinate algebra, minimal primes and covector components. -/
def SchemeDescription (b : ∀ s, Basis (Fin 3) ℂ (A s)) : Prop :=
  let B := collect hA b
  let I := wedgeIdeal B (total Q)
  I = mixedIdeal κ ∧ I.IsRadical ∧ IsReduced (Coord κ ⧸ I) ∧
  (∀ s, block B s = A s ∧
    dualPlane B s = (⨆ t, ⨆ _ : t ≠ s, A t).dualAnnihilator ∧
    finrank ℂ (dualPlane B s) = 3 ∧
    (∀ α, planeIdeal s ≤ RingHom.ker (eval (fun i => α (B i))) ↔ α ∈ dualPlane B s)) ∧
  Function.Injective (dualPlane B) ∧
  (Nonempty κ →
    I = ⨅ s, planeIdeal s ∧ I.minimalPrimes = Set.range planeIdeal ∧
    Function.Injective (planeIdeal (ι := κ)) ∧
    (∀ α, vanishes (total Q) α ↔ ∃ s, α ∈ dualPlane B s) ∧
    ∀ s α, α ∈ dualPlane B s → α ≠ 0 →
      samePiece (total Q) α = (dualPlane B s : Set (Dual ℂ V)) ∧
      recover (total Q) α = A s) ∧
  (IsEmpty κ → I = ⊥)

theorem schemeDescription (hn : ∀ s, Q s ≠ 0) (b : ∀ s, Basis (Fin 3) ℂ (A s)) :
    SchemeDescription hA Q b := by
  obtain ⟨c,hc,he⟩ := total_weighted hA b Q hn
  let B := collect hA b
  let I := wedgeIdeal B (total Q)
  have hm : I = mixedIdeal κ := by
    cases isEmpty_or_nonempty κ with
    | inl =>
      rw [show I = ⊥ from wedge_empty _ _]
      symm
      rw [eq_bot_iff]
      apply Ideal.span_le.mpr
      rintro _ ⟨u,_⟩
      exact isEmptyElim u.1
    | inr => rw [show I = wedgeIdeal B (total Q) from rfl, he, wedge_eq_mixed _ _ hc]
  have hr : I.IsRadical := by
    cases isEmpty_or_nonempty κ with
    | inl => rw [show I = ⊥ from wedge_empty _ _]; exact Ideal.isRadical_bot
    | inr => rw [hm]; exact mixed_radical
  refine ⟨hm, hr, (Ideal.isRadical_iff_quotient_reduced _).mp hr, fun s =>
    ⟨block_collect hA b s, dualPlane_collect hA b s, dualPlane_finrank _ s, plane_zero_iff _ s⟩,
    dualPlane_injective _, ?_, fun _ => wedge_empty _ _⟩
  intro hnκ
  refine ⟨hm.trans mixed_eq_iInf, ?_, planeIdeal_injective, ?_, ?_⟩
  · exact (congrArg Ideal.minimalPrimes hm).trans minimal_mixed
  · rw [he]
    exact vanishes_iff B c hc
  · intro s α hα hne
    rw [he]
    exact ⟨samePiece_eq B c hc hα hne, (recover_eq B c hc hα hne).trans (block_collect hA b s)⟩

include hA in
/-- Equality of the total tensors gives equality of the unordered summands,
including for different index types. -/
theorem uniqueness {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {A' : κ' → Submodule ℂ V}
    (hA' : DirectSum.IsInternal A') (Q' : ∀ s, ⋀[ℂ]^3 (A' s))
    (hd : ∀ s, finrank ℂ (A s) = 3) (hd' : ∀ s, finrank ℂ (A' s) = 3)
    (hn : ∀ s, Q s ≠ 0) (hn' : ∀ s, Q' s ≠ 0)
    (he : total Q = total Q') : Set.range A = Set.range A' := by
  rw [← recovered_total hA Q hd hn, ← recovered_total hA' Q' hd' hn', he]

end Result
end Blocks

/-- A-v66, Lemma `ne:blocks`. The empty-sum case is specified separately
in `SchemeDescription`: its affine scheme is a point, with no blocks. -/
def BlocksStatement : Prop :=
  ∀ (W ι : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Fintype ι] [DecidableEq ι] (A : ι → Submodule ℂ W) (hA : DirectSum.IsInternal A)
    (Q : ∀ s, ⋀[ℂ]^3 (A s)), (∀ s, finrank ℂ (A s) = 3) → (∀ s, Q s ≠ 0) →
    Blocks.recovered (Blocks.total Q) = Set.range A ∧
    ∀ b : ∀ s, Basis (Fin 3) ℂ (A s), Blocks.SchemeDescription hA Q b

theorem blocks : BlocksStatement := by
  intro W ι _ _ _ _ _ A hA Q hd hn
  exact ⟨Blocks.recovered_total hA Q hd hn, Blocks.schemeDescription hA Q hn⟩

end NcCubic.Paper
