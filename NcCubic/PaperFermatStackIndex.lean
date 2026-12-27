/- The integer partition attached to a stack component is the
multiset of sizes of any coordinate partition mapping to that
component. Restricting to the complement of zero preserves this
specific indexing, as well as the cardinality. -/
module
public import NcCubic.PaperFermatStackCounts

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Topology
set_option maxHeartbeats 500000
variable {N : ℕ} (hN : 5 ≤ N)

theorem quotientShape_component (ρ : Partition N) :
    quotientShape hN ⟦componentEquiv hN ρ⟧ = shape ρ :=
  congrArg shape ((componentEquiv hN).symm_apply_apply ρ)

variable {Y : Type*} [TopologicalSpace Y] (q : PrimeSpectrum (Fixed N) → Y)
  (hq : IsQuotientMap q)
  (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y)

def indexed (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y) :
    Shapes N ≃ irreducibleComponents Y :=
  (quotientShape hN).symm.trans (imageEquiv hN q hq hf)

include hq hf in
theorem indexed_apply (ρ : Partition N) :
    (indexed hN q hq hf (shape ρ)).val = q '' locus hN ρ := by
  rw [← quotientShape_component hN ρ,indexed,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

include hq hf in
theorem indexed_both :
    ∃ (e : Shapes N ≃ irreducibleComponents Y)
      (f : Shapes N ≃ irreducibleComponents (nonzero hN q)),
      (∀ ρ : Partition N, (e (shape ρ)).val = q '' locus hN ρ) ∧
      ∀ i, (f i).val = Subtype.val ⁻¹' (e i).val :=
  ⟨indexed hN q hq hf,
    (indexed hN q hq hf).trans
      (openComponents (nonzero_open hN q hq hf) (meets_nonzero hN q hq hf)),
    indexed_apply hN q hq hf,fun _ => rfl⟩

end NcCubic.Paper.Fermat.Symmetry
