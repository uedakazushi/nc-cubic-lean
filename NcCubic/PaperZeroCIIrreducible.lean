/- Positive-dimensional smooth projective complete intersections are
irreducible. Connectedness follows from the punctured local cone. -/
module

public import NcCubic.PaperZeroCIDepth
public import NcCubic.PaperZeroCISmooth
public import NcCubic.PaperZeroCIIntersection
public import NcCubic.PaperZeroCIIntegral
public import NcCubic.PaperZeroCIConnected

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CriticalCover TopologicalSpace
open BlockRank (Potentials)
open PlaneGradient (total)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} [Fintype σ] {I : GrIdeal σ} {ds : List ℕ}

theorem ci_connected (hc : CompleteIntersection I ds) (hd : ds.length + 2 ≤ Fintype.card σ) :
    ConnectedSpace (locus I) := by
  obtain ⟨hl,hdep⟩ := Cone.local_depth hc hd
  exact Cone.connected I (Hartogs.connected hdep)

def PositiveSmooth (I : GrIdeal σ) : Prop :=
  0 < topologicalKrullDim (locus I) →
    ConnectedSpace (locus I) ∧ (Smooth (structureMap I) → IrreducibleSpace (locus I))

theorem ci_irreducible (hc : CompleteIntersection I ds) : PositiveSmooth I := by
  intro hd
  have := ci_connected hc (ci_positive hc hd)
  have := compact I
  refine ⟨by assumption,fun _ => ?_⟩
  have := integral_of_smooth_connected (structureMap I)
  infer_instance

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

theorem block_ci (s : Fin k) : CompleteIntersection (blockIdeal h s) (List.replicate 3 2) := by
  have hc := quadrics_ci _ _ (block_quadrics (h.1 s) (h.2 s))
  rw [Fintype.card_fin] at hc
  exact hc

theorem z_empty_zero (hm : m = 0) : IsEmpty (locus (zIdeal h)) := by
  constructor
  intro x
  let y := embedding (zIdeal h) x
  have he := (mem_locus (zIdeal h) y).mp ⟨x,rfl⟩
  rw [zIdeal_eq,sup_le_iff] at he
  obtain ⟨z,_⟩ := (mem_locus (deltaIdeal h) y).mpr he.1
  exact (delta_empty h hm).false z

theorem z_irreducible (hi : Degeneracy.Isolated (total f)) : PositiveSmooth (zIdeal h) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · intro hd
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).mpr (z_empty_zero h hm)] at hd
    exact (not_lt_of_ge bot_le hd).elim
  · exact ci_irreducible (z_ci h hm hi)

end NcCubic.Paper.ResidualZero
