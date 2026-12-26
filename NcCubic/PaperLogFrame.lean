/- Complete the pairs in the regular blocks to a frame of volume one.
Its last dual covectors are the passive coordinates and the gradients
with the passive components removed. -/
module
public import NcCubic.PaperLogVolume
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank
variable {k m : ℕ}
set_option backward.isDefEq.respectTransparency false

def rows (v : Total k m → Space k m) : Matrix (Total k m) (Total k m) ℂ :=
  Matrix.of fun i j => v i (orientation k m j)

def complementaryRows (m : ℕ) (A : Fin k → Triple) : Base k m → Space k m :=
  Sum.elim (fun l => Pi.single (.inr l) 1) (fun s => embed m s (frame (A s)).last)

def fullFrame (m : ℕ) (A : Fin k → Triple) :=
  rows (Sum.elim (pairRows m A) (complementaryRows m A))

def frameMatrix (g : Triple) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![(frame g).pair 0, (frame g).pair 1, (frame g).last]

theorem frame_reindex (m : ℕ) (A : Fin k → Triple) :
    Matrix.reindex (orientation k m) (orientation k m) (fullFrame m A) =
      Matrix.fromBlocks
        (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
          (Matrix.blockDiagonal fun s => frameMatrix (A s))) 0 0 1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fullFrame, rows,
    Matrix.of_apply, Equiv.apply_symm_apply]
  rcases i with ⟨s,i⟩|i <;> rcases j with ⟨t,j⟩|j
  · by_cases h : s = t
    · subst t
      fin_cases i <;> simp [orientation,pairRows,blockPair,complementaryRows,frameMatrix,embed_block,Matrix.blockDiagonal]
    · fin_cases i <;> simp [orientation,pairRows,blockPair,complementaryRows,frameMatrix,embed_block,
        Matrix.blockDiagonal,h,Ne.symm h]
  · fin_cases i <;> simp [orientation,pairRows,blockPair,complementaryRows]
  · simp [orientation,complementaryRows]
  · simp [orientation,complementaryRows,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem det_fullFrame (m : ℕ) {A : Fin k → Triple} (h : ∀ s, A s ≠ 0) :
    (fullFrame m A).det = 1 := by
  rw [← Matrix.det_reindex_self (orientation k m), frame_reindex, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  simp [frameMatrix,Frame.det _ (h _)]

def complementCovector (m : ℕ) (A : Fin k → Triple) : Base k m → Space k m :=
  Sum.elim (fun l => Pi.single (.inr l) 1) (fun s => embed m s (A s))

theorem dot_complementCovector (A : Fin k → Triple) (v : Space k m) (i : Base k m) :
    v ⬝ᵥ complementCovector m A i =
      Sum.elim (fun l => v (.inr l)) (fun s => A s ⬝ᵥ block v s) i := by
  cases i with
  | inl i => simp [complementCovector]
  | inr s => exact form_embed s (A s) v

theorem block_embed (s : Fin k) (u : Triple) (t : Fin k) :
    block (embed m s u) t = if t = s then u else 0 := by
  ext i
  simp [block,embed_block,ite_apply]

theorem pair_dot_covector (A : Fin k → Triple) (p : PairIndex k) (i : Base k m) :
    pairRows m A p ⬝ᵥ complementCovector m A i = 0 := by
  rw [dot_complementCovector]
  rcases p with ⟨s,j⟩
  cases i with
  | inl l => simp [pairRows,blockPair]
  | inr t =>
    simp only [Sum.elim_inr,pairRows,blockPair,block_embed]
    split
    · next h =>
      subst t
      have h := (frame (A s)).cross
      rw [dotProduct_comm]
      fin_cases j
      · have hd := dot_self_cross ((frame (A s)).pair 0) ((frame (A s)).pair 1)
        rw [h] at hd
        exact hd
      · have hd := dot_cross_self ((frame (A s)).pair 0) ((frame (A s)).pair 1)
        rw [h] at hd
        exact hd
    · simp

theorem complement_dot_covector {A : Fin k → Triple} (h : ∀ s, A s ≠ 0)
    (i j : Base k m) :
    complementaryRows m A i ⬝ᵥ complementCovector m A j = if i = j then 1 else 0 := by
  rw [dot_complementCovector]
  rcases i with i|s <;> rcases j with j|t
  · simp [complementaryRows,Pi.single_apply,eq_comm]
  · simp [complementaryRows,block,dotProduct,Pi.single_apply]
  · simp [complementaryRows]
  · by_cases e : s = t
    · subst t
      simp [complementaryRows,block_embed, Frame.regular _ (h s)]
    · simp [complementaryRows,block_embed,e,Ne.symm e]

end NcCubic.Paper.Log
