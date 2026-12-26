/- Transfer of the rank stratification to an open quotient with
irreducible fibres. This lemma applies to the underlying map on points
of a smooth quotient atlas. -/
module
public import NcCubic.PaperRelativePunctured

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open Topology
variable {N : ℕ} {Y : Type*} [TopologicalSpace Y]

structure Atlas (q : total N → Y) : Prop where
  continuous : Continuous q
  openMap : IsOpenMap q
  surjective : Function.Surjective q
  fibres : ∀ y, IsPreirreducible (q ⁻¹' {y})
  zero : q ⁻¹' (q '' nonzero N) = nonzero N

namespace Atlas
variable {q : total N → Y} (a : Atlas q) (hN : 3 ≤ N)
include a

def pullback : irreducibleComponents Y ≃ irreducibleComponents (total N) :=
  (irreducibleComponentsEquivOfIsPreirreducibleFiber q a.continuous a.openMap
    a.fibres a.surjective).toEquiv

def classify (hN : 3 ≤ N) : Index N ≃ irreducibleComponents Y :=
  (components hN).trans a.pullback.symm

theorem classify_val (i : Index N) : (a.classify hN i).val = q '' component i := rfl

theorem classify_preimage (i : Index N) :
    q ⁻¹' (a.classify hN i).val = component i :=
  congrArg Subtype.val (a.pullback.apply_symm_apply (components hN i))

theorem image_closure (i : Index N) :
    closure (q '' piece i) = (a.classify hN i).val := by
  refine Set.Subset.antisymm (closure_minimal ?_
    (isClosed_of_mem_irreducibleComponents _ (a.classify hN i).property)) ?_
  · rw [classify_val]
    exact Set.image_mono subset_closure
  · rw [classify_val]
    exact image_closure_subset_closure_image a.continuous

theorem dimension_preimage (i : Index N) :
    topologicalKrullDim (q ⁻¹' (a.classify hN i).val) =
      (pairDimension N (count i) : WithBot ℕ∞) := by
  rw [classify_preimage,component_dimension]

include hN in
theorem meets (Z : Set Y) (hz : Z ∈ irreducibleComponents Y) :
    (Z ∩ q '' nonzero N).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := meets_nonzero hN _ (a.pullback ⟨Z,hz⟩).property
  exact ⟨q x,hx,x,hx',rfl⟩

def classify_nonzero (hN : 3 ≤ N) : Index N ≃ irreducibleComponents (q '' nonzero N) :=
  (a.classify hN).trans (Fermat.openComponents (a.openMap _ (nonzero_open _)) (a.meets hN))

include hN in
theorem count_all : Nat.card (irreducibleComponents Y) = N/3 :=
  (Nat.card_congr (a.classify hN).symm).trans (Nat.card_fin _)

include hN in
theorem count_nonzero : Nat.card (irreducibleComponents (q '' nonzero N)) = N/3 :=
  (Nat.card_congr (a.classify_nonzero hN).symm).trans (Nat.card_fin _)

end Atlas
end NcCubic.Paper.Relative
