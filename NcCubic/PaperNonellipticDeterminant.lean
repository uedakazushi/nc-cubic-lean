/- The tangent calculation upgrades to equality of ideals on an open
neighborhood. We factor generators along the 33 transverse variables.
Their coefficient rows span at P₀, so Cramer's rule gives one element
equal to 1 there that kills the entire difference of ideals. -/
module

public import NcCubic.PaperNonellipticPlane
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial Matrix

/-- A polynomial in the ideal of the plane, given by its factorization. -/
def relation (f : Slot → Param) : Param := ∑ j, f j * transverse j

/-- Evaluations of the rows in polynomial factorizations of equations. -/
def rows (ε : Kind) : Submodule ℂ (Slot → ℂ) where
  carrier := {x | ∃ f : Slot → Param, relation f ∈ poissonIdeal ε ∧
    ∀ j, atPoint v₀ (f j) = x j}
  zero_mem' := by
    refine ⟨0, ?_, by simp⟩
    simp [relation]
  add_mem' := by
    rintro x y ⟨f,hf,he⟩ ⟨g,hg,he'⟩
    refine ⟨f+g, ?_, by simp [he,he']⟩
    simpa [relation, add_mul, Finset.sum_add_distrib] using (poissonIdeal ε).add_mem hf hg
  smul_mem' := by
    rintro t x ⟨f,hf,he⟩
    refine ⟨fun j => C t * f j, ?_, ?_⟩
    · simpa [relation, Finset.mul_sum, mul_assoc] using (poissonIdeal ε).mul_mem_left (C t) hf
    · intro j
      rw [map_mul, he]
      simp [atPoint]

theorem atJet_relation (v : Col → ℂ) (f : Slot → Param) :
    atJet v (relation f) = jet 0 (∑ j, atPoint v₀ (f j) * v (selectCol j)) := by
  apply TrivSqZeroExt.ext
  · rw [jet_fst, relation, map_sum, TrivSqZeroExt.fst_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, TrivSqZeroExt.fst_mul, transverse, atJet_X, jet_fst,
      v₀, planeMap_transverse, mul_zero]
  · rw [jet_snd, relation, map_sum, TrivSqZeroExt.snd_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, TrivSqZeroExt.snd_mul, transverse, atJet_X, jet_fst, jet_snd, atJet_fst,
      v₀, planeMap_transverse, MulOpposite.op_zero, zero_smul, add_zero, smul_eq_mul]

theorem rows_top (ε : Kind) : rows ε = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let v : Col → ℂ := Function.extend selectCol (fun i => φ (Pi.single i 1)) 0
  have hv (i : Slot) : v (selectCol i) = φ (Pi.single i 1) :=
    selectCol_mono.injective.extend_apply _ _ _
  have ht : poissonIdeal ε ≤ RingHom.ker (atJet v).toRingHom := by
    intro p hp
    have hmem := poissonIdeal_le_plane ε hp
    rw [planeIdeal_span, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f,hf⟩ := hmem
    change relation f = p at hf
    subst p
    let x : Slot → ℂ := fun j => atPoint v₀ (f j)
    have he : φ x = 0 := hφ x ⟨f,hp,fun _ => rfl⟩
    rw [← (Pi.basisFun ℂ Slot).sum_repr x, map_sum] at he
    simp only [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at he
    change atJet v (relation f) = 0
    rw [atJet_relation]
    simp only [hv]
    exact (congrArg (jet 0) he).trans jet_zero
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp
    ((plane_range (R := ℂ)) ▸ tangent_le ε v ht : v ∈ LinearMap.range planeMap)
  apply (Pi.basisFun ℂ Slot).ext
  intro j
  rw [Pi.basisFun_apply, ← hv, ← hw, planeMap_transverse]
  rfl

theorem relation_matrix (ε : Kind) :
    ∃ M : Matrix Slot Slot Param,
      (∀ i, M.mulVec transverse i ∈ poissonIdeal ε) ∧
      (atPoint v₀).toRingHom.mapMatrix M = 1 := by
  have h (i : Slot) : ∃ f : Slot → Param, relation f ∈ poissonIdeal ε ∧
      ∀ j, atPoint v₀ (f j) = (1 : Matrix Slot Slot ℂ) i j := by
    change (1 : Matrix Slot Slot ℂ) i ∈ rows ε
    rw [rows_top]
    trivial
  choose f hf he using h
  refine ⟨Matrix.of f, hf, ?_⟩
  exact Matrix.ext he

/-- One denominator for every transverse variable and therefore
for the whole ideal. This gives equality as schemes on that open. -/
theorem common_denominator (ε : Kind) :
    ∃ D : Param, atPoint v₀ D = 1 ∧
      ∀ p ∈ planeIdeal, D * p ∈ poissonIdeal ε := by
  obtain ⟨M,hM,h1⟩ := relation_matrix ε
  refine ⟨M.det, ?_, ?_⟩
  · change (atPoint v₀).toRingHom M.det = 1
    rw [RingHom.map_det, h1, Matrix.det_one]
  · have hcol (j : Slot) : M.det * transverse j ∈ poissonIdeal ε := by
      have h : M.adjugate.mulVec (M.mulVec transverse) j ∈ poissonIdeal ε := by
        rw [Matrix.mulVec, dotProduct]
        apply Ideal.sum_mem
        exact fun i _ => Ideal.mul_mem_left _ _ (hM i)
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      exact h
    intro p hp
    rw [planeIdeal_span, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨f,rfl⟩ := hp
    rw [Finset.mul_sum]
    apply Ideal.sum_mem
    intro i _
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hcol i)

theorem plane_atPoint : planeIdeal ≤ RingHom.ker (atPoint v₀).toRingHom := by
  intro p hp
  change atPoint (planeMap ![1,1]) p = 0
  rw [atPoint_planeMap, AlgHom.comp_apply, show project p = 0 from hp, map_zero]

theorem plane_minimal (ε : Kind) : planeIdeal ∈ (poissonIdeal ε).minimalPrimes := by
  obtain ⟨D,hD,h⟩ := common_denominator ε
  refine ⟨⟨inferInstance, poissonIdeal_le_plane ε⟩, ?_⟩
  rintro J ⟨hJ,hIJ⟩ hJP p hp
  apply (hJ.mem_or_mem (hIJ (h p hp))).resolve_left
  intro hmem
  exact one_ne_zero (hD.symm.trans (plane_atPoint (hJP hmem)))

end NcCubic.Paper.Nonelliptic
