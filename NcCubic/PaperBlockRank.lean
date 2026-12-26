/- Reviewed pointwise and generic rank statements used in the normal form theorem. -/
module
public import NcCubic.TangentRank

@[expose] public noncomputable section
namespace NcCubic.Paper
open Module MvPolynomial Matrix BlockRank CubicLocus
open scoped Classical

/-- The pointwise image test includes the zero-gradient case, even on a
singular plane restriction. The generic conclusions use the same gradient
and the same cubic in both spaces. -/
def BlockRankStatement : Prop :=
  (∀ (k m : ℕ) (A : Fin k → Triple) (x : Space k m),
    finrank ℂ (sharp m A).range = 2 * (Finset.univ.filter fun s => A s ≠ 0).card ∧
    (x ∈ (sharp m A).range ↔ (∀ i, x (.inr i) = 0) ∧
      ∀ s, if A s = 0 then block x s = 0 else A s ⬝ᵥ block x s = 0)) ∧
  ∀ (N k m : ℕ), 5 ≤ N → N = 3*k+m →
    ∀ (F : CubicPolynomial N), F.IsHomogeneous 3 → HasIsolatedGradientZero F →
    ∀ (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)) (f : Potentials k m),
      (∀ s, (f s).IsHomogeneous 3) → polynomialInBasis F b = ∑ s, part f s →
      let G := polynomialInBasis F b
      (∀ x g h, eval x (JacobianBlocks.blockBracket f g h) =
        differential h x (sharp m (grad G x) (differential g x))) ∧
      Generically 0 (fun x => RegularAt G x ∧ finrank ℂ (sharp m (grad G x)).range = 2*k ∧
        finrank ℂ (ambientSharp G x).range = 2*k) ∧
      Generically G (fun x => RegularAt G x ∧ finrank ℂ (ambientSharp G x).range = 2*k ∧
        finrank ℂ (restrictedSharp G x).range = 2*k)

theorem blockRank : BlockRankStatement := by
  refine ⟨fun k m A x => ⟨rank_sharp A m, mem_sharp_range A x⟩, ?_⟩
  intro N k m hN hkm F hF hiso b f hf hsum
  obtain ⟨ha,hx⟩ := generic_in_basis hN hF hiso hkm b hf hsum
  refine ⟨eval_blockBracket hsum, ha.mono (fun _ _ h r => ⟨r,regular_ranks h r⟩),
    hx.mono ?_⟩
  intro x _ h r
  exact ⟨r,(regular_ranks h r).2,(restricted_rank _ _).trans (regular_ranks h r).2⟩

end NcCubic.Paper
