/- The positive finite lower bound is attained on at least one irreducible
component. This step does not need Noetherianity or finite dimension. -/
module
public import Mathlib.Order.SuccPred.ENat
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

@[expose] public section
namespace NcCubic.Paper.Bondal
open AlgebraicGeometry

theorem exists_component (X : Type*) [TopologicalSpace X] (d : ℕ)
    (h : ↑(d+1) ≤ topologicalKrullDim X) :
    ∃ W ∈ irreducibleComponents X, ↑(d+1) ≤ topologicalKrullDim W := by
  rw [Nat.cast_add, Nat.cast_one, ENat.WithBot.add_one_le_iff,
    topologicalKrullDim_eq_iSup_irreducibleComponents, lt_iSup_iff] at h
  obtain ⟨W, hW⟩ := h
  obtain ⟨hW, hd⟩ := lt_iSup_iff.mp hW
  refine ⟨W,hW,?_⟩
  rw [Nat.cast_add,Nat.cast_one,ENat.WithBot.add_one_le_iff]
  exact hd

end NcCubic.Paper.Bondal
