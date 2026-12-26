/- A-v66, Lemma pg-quadratic-lie. -/
module

public import NcCubic.BlockClassification
public import NcCubic.BlockNonzero
public import NcCubic.ExteriorComparison

@[expose] public section
noncomputable section
namespace NcCubic.Paper
open HessianCompatibility

variable {N k m : ℕ}

namespace VolumeBlocks

/-- The three basis vectors of one block. -/
def vectors (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) (j : Fin 3) : CoordinateSpace N := b (Sum.inl (s, j))

def space (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) : Submodule ℂ (CoordinateSpace N) :=
  Submodule.span ℂ (Set.range (vectors b s))

theorem independent (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)) :
    iSupIndep (space b) := by
  intro s
  let S : Set (BlockIndex k m) := Set.range fun j : Fin 3 => Sum.inl (s, j)
  apply (b.linearIndependent.disjoint_span_image (disjoint_compl_right (a := S))).mono
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · refine iSup_le fun t => iSup_le fun hts => Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Sum.inl (t, j), ?_, rfl⟩
    rintro ⟨i, hi⟩
    exact hts (congrArg Prod.fst (Sum.inl.inj hi)).symm

def basis (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) : Module.Basis (Fin 3) ℂ (space b s) :=
  Module.Basis.span (v := vectors b s)
    (b.linearIndependent.comp (fun j : Fin 3 => Sum.inl (s, j)) (by
      intro i j hij
      exact congrArg Prod.snd (Sum.inl.inj hij)))

def volume (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) : ⋀[ℂ]^3 (space b s) :=
  exteriorPower.ιMulti ℂ 3 (basis b s)

theorem map_volume (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) :
    exteriorPower.map 3 (space b s).subtype (volume b s) =
      exteriorPower.ιMulti ℂ 3 (vectors b s) := by
  rw [volume, exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  exact Module.Basis.coe_span_apply _ _

theorem volume_ne_zero (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (s : Fin k) : volume b s ≠ 0 := by
  let α : Fin 3 → Covector N := fun i => b.coord (Sum.inl (s, i))
  have hm : (fun i j : Fin 3 => α i (vectors b s j)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp [α, vectors, Module.Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have h : exteriorTrivectorEquiv N
      (exteriorPower.map 3 (space b s).subtype (volume b s)) α = 1 := by
    rw [map_volume, exteriorTrivectorEquiv_volume, hm, Matrix.det_one]
  intro hz
  rw [hz, map_zero, map_zero] at h
  exact zero_ne_one h

end VolumeBlocks

/-- The independent subspaces are exhibited in V itself and each summand
belongs to the exterior cube of its own three-dimensional subspace.
The zero tensor gives precisely the empty decomposition. -/
def QuadraticStatement : Prop :=
  ∀ (N : ℕ) (P : ⋀[ℂ]^3 (CoordinateSpace N)),
    (∀ v : CoordinateSpace N, v ≠ 0 →
      ∃ H ∈ compatibleForms (exteriorTrivectorEquiv N P), H v v ≠ 0) →
    ∃ (k : ℕ) (W : Fin k → Submodule ℂ (CoordinateSpace N))
      (T : ∀ s, ⋀[ℂ]^3 (W s)),
      iSupIndep W ∧ (∀ s, Module.finrank ℂ (W s) = 3) ∧ (∀ s, T s ≠ 0) ∧
      P = ∑ s, exteriorPower.map 3 (W s).subtype (T s) ∧ (P = 0 ↔ k = 0)

theorem quadratic : QuadraticStatement := by
  intro N P hfree
  obtain ⟨k, m, b, hb⟩ := TrivectorBlocks.has_block_trivector_of_basepoint_free
    (exteriorTrivectorEquiv N P) hfree
  have hsum := (hasBlockTrivector_iff_exterior _ b).mp hb
  rw [LinearEquiv.symm_apply_apply] at hsum
  refine ⟨k, VolumeBlocks.space b, VolumeBlocks.volume b, VolumeBlocks.independent b,
    ?_, VolumeBlocks.volume_ne_zero b, ?_, ?_⟩
  · intro s
    rw [Module.finrank_eq_card_basis (VolumeBlocks.basis b s), Fintype.card_fin]
  · simp_rw [VolumeBlocks.map_volume]
    exact hsum
  · constructor
    · intro hz
      by_contra hk
      exact blockTrivector_ne_zero _ (Nat.one_le_iff_ne_zero.mpr hk) b hb
        (by rw [hz, map_zero])
    · intro hk
      subst k
      simpa using hsum

end NcCubic.Paper
