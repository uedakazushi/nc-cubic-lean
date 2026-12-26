/- Hartogs extension for polynomial tensors in the full range p < n.
No assumptions on the degrees or codimension are used in this step. -/
module

public import NcCubic.PaperVanishingConormal

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n p : ℕ} (Z : Variety r n)

theorem exact (hd : (2 : ℕ∞) ≤ Module.depth (S r) (origin r) (Z.tensors p)) :
    Function.Exact (Z.relations p) (Z.contract p) := by
  intro h
  constructor
  · intro hh
    refine Z.extend (hd.trans (depth_sum _ _)) _ (Z.relations_injective p) ?_ ?_ h ?_
    · intro v hv
      funext j
      apply Subtype.ext
      apply Z.torsion_free
      intro a
      obtain ⟨k,hk⟩ := hv a
      exact ⟨k,congrArg Subtype.val (congrFun hk j)⟩
    · intro f hf v
      funext j
      exact Subtype.ext (Z.killed f hf (v j).val)
    · intro x
      obtain ⟨e,he⟩ := exists_minor x
      exact ⟨_,he,Z.jac_kills h hh e⟩
  · rintro ⟨u,rfl⟩
    exact Z.contract_relations u

theorem tensor_depth (hp : p ≤ n) :
    (↑(n+1-p) : ℕ∞) ≤ Module.depth (S r) (origin r) (Z.tensors p) := by
  induction p with
  | zero => simpa using Z.tensor_depth_zero
  | succ p ih =>
    have ht := ih (by omega)
    have hd : (2 : ℕ∞) ≤ Module.depth (S r) (origin r) (Z.tensors p) :=
      le_trans (by norm_cast; omega) ht
    apply le_trans _ (depth_step (origin r) _ _ (Z.exact hd)
      (Z.relations_injective p) (Z.contract_surjective p))
    apply le_trans _ (tsub_le_tsub_right ht 1)
    rw [show n+1-(p+1) = n+1-p-1 by omega, ENat.natCast_sub, Nat.cast_one]

def Regular (u : Z.Value p) : Prop :=
  ∀ x : Z.Point, ∃ f : S r, eval x.coord f ≠ 0 ∧ f • u ∈ Z.tensors p

theorem polynomial (hp : p < n) (u : Z.Value p) (hu : Z.Regular u) : u ∈ Z.tensors p := by
  have hd : (2 : ℕ∞) ≤ Module.depth (S r) (origin r) (Z.tensors p) :=
    le_trans (by norm_cast; omega) (Z.tensor_depth hp.le)
  rw [← Submodule.range_subtype (Z.tensors p)]
  refine Z.extend hd _ (Submodule.subtype_injective _) Z.torsion_free Z.killed u ?_
  rwa [Submodule.range_subtype]

end NcCubic.Paper.LowTwist.Variety
