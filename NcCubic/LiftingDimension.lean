/- Positive dimension for the connected components of the centre.
In a Noetherian T₀ space a connected component has positive Krull
dimension precisely when its underlying set is nontrivial. -/
module
public import NcCubic.LiftingThickening
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry TopologicalSpace Order

theorem positive_dimension_iff (X : Type*) [TopologicalSpace X] [T0Space X]
    [NoetherianSpace X] [PreconnectedSpace X] :
    0 < topologicalKrullDim X ↔ Nontrivial X := by
  constructor
  · intro h
    by_contra! he
    have : Subsingleton X := he
    exact h.not_ge (topologicalKrullDim_zero_of_discreteTopology X)
  intro h
  by_contra! hd
  obtain ⟨x,y,hxy⟩ := h
  let Z := irreducibleComponent x
  have hz := irreducibleComponent_mem_irreducibleComponents x
  have hc : IsClosed Z := isClosed_of_mem_irreducibleComponents _ hz
  have hsp {a b : X} (ha : a ∈ Z) (hb : b ∈ Z) : a ⤳ b := by
    let A : IrreducibleCloseds X := ⟨closure {a},isIrreducible_singleton.closure,isClosed_closure⟩
    let B : IrreducibleCloseds X := ⟨Z,hz.1,hc⟩
    have he : A ≤ B := closure_minimal (Set.singleton_subset_iff.mpr ha) hc
    have hf : B ≤ A := krullDim_nonpos_iff_forall_isMax.mp hd A he
    exact specializes_iff_mem_closure.mpr (hf hb)
  have hs : Z.Subsingleton := fun _ ha _ hb =>
    inseparable_iff_eq.mp ((hsp ha hb).antisymm (hsp hb ha))
  obtain ⟨U,ho,⟨z,hz'⟩,hsub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hz
  have e : Z = U := Set.Subset.antisymm (fun a ha => hs (hsub hz') ha ▸ hz') hsub
  have hcl : IsClopen Z := ⟨hc,e.symm ▸ ho⟩
  rw [hcl.eq_univ ⟨z,hsub hz'⟩] at hs
  exact hxy (hs (Set.mem_univ x) (Set.mem_univ y))

theorem positive_iff {n : ℕ} (I : (P n).IdealSheafData) :
    Positive I ↔ ∀ x : I.subscheme, 0 < topologicalKrullDim (connectedComponent x) := by
  have hp := proper_closed I
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace (projection I)
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (projection I)
  have : IsNoetherian I.subscheme := ⟨⟩
  refine forall_congr' fun x => ?_
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact (positive_dimension_iff (connectedComponent x)).trans Set.nontrivial_coe_sort |>.symm

end NcCubic.Paper.Lifting
