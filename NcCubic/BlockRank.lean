/- Pointwise sharp maps in the coordinates of A-v66, §3. -/
module

public import NcCubic.Statement
public import NcCubic.ProjectiveRank
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public noncomputable section

namespace NcCubic.BlockRank
open Module LinearMap Matrix
open scoped Classical

abbrev Triple := Fin 3 → ℂ
abbrev Space (k m : ℕ) := BlockIndex k m → ℂ

/-- The complex bilinear dot product, without conjugation. -/
abbrev form {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) :=
  dotProductEquiv ℂ ι a

theorem cross_range {a : Triple} (ha : a ≠ 0) :
    (crossProduct a).range = (form a).ker := by
  have hn : form a ≠ 0 := (dotProductEquiv ℂ _).map_ne_zero_iff.mpr ha
  obtain ⟨w, hw⟩ := LinearMap.surjective hn 1
  change a ⬝ᵥ w = 1 at hw
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact dot_self_cross a v
  · intro hy
    change a ⬝ᵥ y = 0 at hy
    refine ⟨y ⨯₃ w, ?_⟩
    rw [cross_cross_eq_smul_sub_smul', hw, dotProduct_comm y a, hy,
      one_smul, zero_smul, sub_zero]

theorem cross_rank (a : Triple) :
    finrank ℂ (crossProduct a).range = if a ≠ 0 then 2 else 0 := by
  split
  next h =>
    rw [cross_range h]
    have hn : form a ≠ 0 := (dotProductEquiv ℂ _).map_ne_zero_iff.mpr h
    have hdim := Dual.finrank_ker_add_one_of_ne_zero hn
    rw [finrank_pi, Fintype.card_fin] at hdim
    omega
  next h => simp [not_ne_iff.mp h]

variable {k m : ℕ}

def block (x : Space k m) (s : Fin k) : Triple := fun i => x (.inl (s,i))

def extend (v : Fin k → Triple) : Space k m :=
  Sum.elim (fun si => v si.1 si.2) (fun _ => 0)

/-- The coefficient vector of the covector is read in the dual basis. -/
def sharp (m : ℕ) (A : Fin k → Triple) :
    Dual ℂ (Space k m) →ₗ[ℂ] Space k m where
  toFun φ := extend fun s => A s ⨯₃ block ((dotProductEquiv ℂ _).symm φ) s
  map_add' φ ψ := by
    rw [map_add]
    funext i
    rcases i with ⟨s,j⟩ | i
    · exact congrFun (map_add (crossProduct (A s)) (block _ s) (block _ s)) j
    · exact (zero_add _).symm
  map_smul' c φ := by
    rw [map_smul]
    funext i
    rcases i with ⟨s,j⟩ | i
    · exact congrFun (map_smul (crossProduct (A s)) c (block _ s)) j
    · exact (smul_zero c).symm

variable (A : Fin k → Triple)

theorem sharp_form (u : Space k m) :
    sharp m A (form u) = extend (fun s => A s ⨯₃ block u s) := by
  change extend (fun s => A s ⨯₃ block ((dotProductEquiv ℂ _).symm (form u)) s) = _
  simp only [form, LinearEquiv.symm_apply_apply]

theorem form_extend (v : Space k m) (w : Fin k → Triple) :
    form v (extend w) = ∑ s, block v s ⬝ᵥ w s := by
  change (∑ i, v i * extend w i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [extend, block, dotProduct]

theorem sharp_alt (φ : Dual ℂ (Space k m)) : φ (sharp m A φ) = 0 := by
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ _).surjective φ
  rw [sharp_form, form_extend]
  simp

/-- Extend the product of the individual images by zero at the centre. -/
def assemble (m : ℕ) : (∀ s, (crossProduct (A s)).range) →ₗ[ℂ] Space k m where
  toFun v := extend fun s => v s
  map_add' _ _ := by
    funext i
    cases i with
    | inl => rfl
    | inr => exact (zero_add _).symm
  map_smul' c _ := by
    funext i
    cases i with
    | inl => rfl
    | inr => exact (smul_zero c).symm

theorem assemble_injective : Function.Injective (assemble A m) := by
  intro v w h
  funext s
  exact Subtype.ext (funext fun i => congrFun h (.inl (s,i)))

theorem sharp_range : (sharp m A).range = (assemble A m).range := by
  ext x
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ _).surjective φ
    rw [sharp_form]
    exact ⟨fun s => ⟨_, block u s, rfl⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    choose u hu using fun s => (v s).property
    refine ⟨form (extend u), ?_⟩
    rw [sharp_form]
    change extend (fun s => A s ⨯₃ u s) = extend (fun s => (v s).val)
    exact congrArg extend (funext hu)

theorem rank_sharp (m : ℕ) :
    finrank ℂ (sharp m A).range = 2 * (Finset.univ.filter fun s => A s ≠ 0).card := by
  rw [sharp_range, finrank_range_of_inj (assemble_injective A), finrank_pi_fintype]
  simp_rw [cross_rank]
  rw [Finset.sum_ite]
  simp [mul_comm]

theorem mem_sharp_range (x : Space k m) :
    x ∈ (sharp m A).range ↔ (∀ i, x (.inr i) = 0) ∧
      ∀ s, if A s = 0 then block x s = 0 else A s ⬝ᵥ block x s = 0 := by
  rw [sharp_range]
  have aux (s : Fin k) (y : Triple) :
      y ∈ (crossProduct (A s)).range ↔ if A s = 0 then y = 0 else A s ⬝ᵥ y = 0 := by
    split
    next h => simp [h]
    next h => rw [cross_range h]; rfl
  simp_rw [← aux]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun _ => rfl, fun s => (v s).property⟩
  · rintro ⟨hc, hb⟩
    refine ⟨fun s => ⟨_, hb s⟩, ?_⟩
    funext i
    rcases i with ⟨s,j⟩ | i
    · rfl
    · exact (hc i).symm

theorem rank_projective {x : Space k m} (hx : x ≠ 0) :
    finrank ℂ (ProjectiveRank.quotientSharp (sharp m A) (ℂ ∙ x)).range =
    if x ∈ (sharp m A).range then 2 * (Finset.univ.filter fun s => A s ≠ 0).card - 2
    else 2 * (Finset.univ.filter fun s => A s ≠ 0).card := by
  rw [ProjectiveRank.projective_rank (sharp_alt A) (finrank_span_singleton hx),
    Submodule.span_singleton_le_iff_mem, rank_sharp]

end NcCubic.BlockRank
