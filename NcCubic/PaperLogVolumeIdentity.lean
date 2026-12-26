/- Contracting the volume by all block pairs leaves precisely the wedge
of the complementary covectors, including along the rank-drop locus. -/
module
public import NcCubic.PaperLogFrame
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank
variable {k m : ℕ}
set_option backward.isDefEq.respectTransparency false

def oriented (x : Space k m) : Total k m → ℂ := x ∘ orientation k m

theorem rows_mulVec (v : Total k m → Space k m) (x : Space k m) (i : Total k m) :
    (rows v *ᵥ oriented x) i = v i ⬝ᵥ x := by
  exact Equiv.sum_comp (orientation k m) (fun j => v i j * x j)

theorem frame_mulVec_covector {A : Fin k → Triple} (h : ∀ s, A s ≠ 0)
    (i : Base k m) :
    fullFrame m A *ᵥ oriented (complementCovector m A i) = Pi.single (.inr i) 1 := by
  funext j
  rw [fullFrame,rows_mulVec]
  cases j <;> simp [pair_dot_covector, complement_dot_covector h, Pi.single_apply]

theorem column_adjugate {A : Fin k → Triple} (h : ∀ s, A s ≠ 0)
    (i : Base k m) :
    (fullFrame m A).adjugate.col (.inr i) = oriented (complementCovector m A i) := by
  rw [← Matrix.mulVec_single_one, ← frame_mulVec_covector h, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, det_fullFrame _ h, one_smul, Matrix.one_mulVec]

theorem change_columns {A : Fin k → Triple} (h : ∀ s, A s ≠ 0)
    (v : Base k m → Space k m) :
    let B := rows (Sum.elim (pairRows m A) v) * (fullFrame m A).adjugate
    B = Matrix.fromBlocks 1 0 B.toBlocks₂₁ (complementary A v)ᵀ := by
  intro B
  ext i j
  cases i with
  | inl i =>
    have ht : B (.inl i) j = (1 : Matrix (Total k m) (Total k m) ℂ) (.inl i) j := by
      change (fullFrame m A * (fullFrame m A).adjugate) (.inl i) j = _
      rw [Matrix.mul_adjugate, det_fullFrame _ h, one_smul]
    rw [ht]
    cases j <;> simp [Matrix.one_apply]
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change (rows (Sum.elim (pairRows m A) v) *ᵥ
        (fullFrame m A).adjugate.col (.inr j)) (.inr i) = complementary A v j i
      rw [column_adjugate h, rows_mulVec, dot_complementCovector]
      rfl

theorem volume_regular {A : Fin k → Triple} (h : ∀ s, A s ≠ 0)
    (v : Base k m → Space k m) :
    volume k m (Sum.elim (pairRows m A) v) = (complementary A v).det := by
  change (rows (Sum.elim (pairRows m A) v)).det = _
  have hd := congrArg Matrix.det (change_columns h v)
  simpa only [Matrix.det_mul, Matrix.det_adjugate, det_fullFrame _ h, one_pow, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_transpose] using hd

theorem volume_singular {A : Fin k → Triple} (s : Fin k) (h : A s = 0)
    (v : Base k m → Space k m) :
    volume k m (Sum.elim (pairRows m A) v) = 0 := by
  rw [volume_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero (.inl (s,0))
  intro j
  simp only [Matrix.of_apply,Sum.elim_inl,pairRows,blockPair,(frame (A s)).singular h,embed_zero]
  rfl

/-- The affine volume identity, including the exact scalar and rank drops. -/
theorem volume_identity {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (v : Base k m → Space k m) :
    contractVolume v ((blockTensor m (grad F x))^k) =
      (k.factorial : ℂ) * dWedge (system f) x v := by
  rw [contractVolume_power]
  by_cases h : ∀ s, grad F x s ≠ 0
  · rw [volume_regular h,dWedge_system hsum]
  · push Not at h
    obtain ⟨s,hs⟩ := h
    rw [volume_singular s hs, dWedge_system_singular hsum x v s hs]

end NcCubic.Paper.Log
