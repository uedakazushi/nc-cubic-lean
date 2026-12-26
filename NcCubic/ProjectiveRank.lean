/- The rank of a bivector after projection along a line.
Source: poisson-cubic, lemma lem:pg-projective-rank. -/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace NcCubic.ProjectiveRank

open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {b : Dual K V →ₗ[K] V} {L : Submodule K V}

/-- The sharp map of the pushforward bivector. Covectors on the quotient are
pulled back before applying the original sharp map and projecting its value. -/
def quotientSharp (b : Dual K V →ₗ[K] V) (L : Submodule K V) :
    Dual K (V ⧸ L) →ₗ[K] (V ⧸ L) :=
  L.mkQ.comp (b.comp L.mkQ.dualMap)

/-- Alternation is preserved on the quotient. -/
theorem quotientSharp_alternating (hb : ∀ φ : Dual K V, φ (b φ) = 0)
    (L : Submodule K V) (ψ : Dual K (V ⧸ L)) :
    ψ (quotientSharp b L ψ) = 0 :=
  hb (L.mkQ.dualMap ψ)

/-- A preimage of a nonzero vector in the line annihilates the entire line
by alternation, hence already comes from a covector on the quotient. -/
theorem range_inf_line (hb : ∀ φ : Dual K V, φ (b φ) = 0) (hL : finrank K L = 1) :
    (b.comp L.mkQ.dualMap).range ⊓ L = b.range ⊓ L := by
  rw [range_comp, range_dualMap_eq_dualAnnihilator_ker, ker_mkQ]
  apply le_antisymm
  · exact inf_le_inf_right _ map_le_range
  · rintro x ⟨⟨φ, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    by_cases hz : b φ = 0
    · rw [hz]
      exact zero_mem _
    refine ⟨φ, (mem_dualAnnihilator _).mpr ?_, rfl⟩
    intro y hy
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hL hx hz] at hy
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
    rw [map_smul, hb, smul_zero]

variable [FiniteDimensional K V]

/-- Rank-nullity applied to the projection on the image of an arbitrary map. -/
theorem rank_mkQ_comp {U : Type*} [AddCommGroup U] [Module K U]
    (f : U →ₗ[K] V) (L : Submodule K V) :
    finrank K (L.mkQ.comp f).range + finrank K (f.range ⊓ L : Submodule K V) =
      finrank K f.range := by
  have h := (L.mkQ.comp f.range.subtype).finrank_range_add_finrank_ker
  rw [range_comp, range_subtype, ker_comp, ker_mkQ,
    (equivMapOfInjective f.range.subtype f.range.injective_subtype _).finrank_eq,
    map_comap_eq, range_subtype] at h
  rw [range_comp]
  exact h

/-- Pulling back the covectors has the same rank cost as projecting the values.
Indeed, the two maps are negatives of one another's transpose. -/
theorem rank_sharp_comp_dual (hb : ∀ φ : Dual K V, φ (b φ) = 0) (L : Submodule K V) :
    finrank K (b.comp L.mkQ.dualMap).range = finrank K (L.mkQ.comp b).range := by
  have hskew (φ ψ : Dual K V) : φ (b ψ) = -ψ (b φ) := by
    have h := hb (φ + ψ)
    rw [map_add, LinearMap.add_apply, map_add, map_add, hb, hb, zero_add, add_zero] at h
    exact add_eq_zero_iff_eq_neg.mp h
  have hdual : (L.mkQ.comp b).dualMap =
      -((Dual.eval K V).comp (b.comp L.mkQ.dualMap)) := by
    ext φ ψ
    exact hskew (L.mkQ.dualMap φ) ψ
  have h := (L.mkQ.comp b).finrank_range_dualMap_eq_finrank_range
  have hinj : Function.Injective (Dual.eval K V) := (evalEquiv K V).injective
  rw [hdual, range_neg, range_comp, ← (equivMapOfInjective _ hinj _).finrank_eq] at h
  exact h

/-- Exact rank identity without natural-number subtraction. -/
theorem rank_quotient_add (hb : ∀ φ : Dual K V, φ (b φ) = 0) (hL : finrank K L = 1) :
    finrank K (quotientSharp b L).range + 2 * finrank K (b.range ⊓ L : Submodule K V) =
      finrank K b.range := by
  have h := rank_mkQ_comp (b.comp L.mkQ.dualMap) L
  rw [range_inf_line hb hL, rank_sharp_comp_dual hb] at h
  unfold quotientSharp
  rw [two_mul, ← add_assoc, h, rank_mkQ_comp]

open scoped Classical in
/-- Projecting a bivector along a line lowers its rank by two precisely when
the line lies in the image of its sharp map (lem:pg-projective-rank). -/
theorem projective_rank (hb : ∀ φ : Dual K V, φ (b φ) = 0) (hL : finrank K L = 1) :
    finrank K (quotientSharp b L).range =
      if L ≤ b.range then finrank K b.range - 2 else finrank K b.range := by
  have h := rank_quotient_add hb hL
  split
  next hle =>
    rw [inf_eq_right.mpr hle, hL] at h
    omega
  next hn =>
    have he : b.range ⊓ L = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      by_contra hx0
      apply hn
      rw [eq_span_singleton_of_mem_of_finrank_eq_one hL hx.2 hx0]
      exact span_le.mpr (Set.singleton_subset_iff.mpr hx.1)
    rw [he] at h
    simpa using h

open scoped Classical in
/-- The two cases with the original rank written as `2 * r`. -/
theorem projective_rank_of_rank_eq (hb : ∀ φ : Dual K V, φ (b φ) = 0)
    (hL : finrank K L = 1) {r : ℕ} (hr : finrank K b.range = 2 * r) :
    finrank K (quotientSharp b L).range = if L ≤ b.range then 2 * r - 2 else 2 * r := by
  rw [projective_rank hb hL, hr]

end NcCubic.ProjectiveRank
