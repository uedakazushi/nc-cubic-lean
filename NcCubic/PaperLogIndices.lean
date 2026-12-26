/- Indexing the passive coordinates and cubic factors, with the first
factor distinguished on the ambient space and the last one on X. -/
module
public import NcCubic.PaperLogComplement
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {k m : ℕ} {I J : Type}

def firstIndex (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv n).symm)

def lastIndex (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  (Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' (Fin.last n)).symm

def firstCenter (k m : ℕ) : Unit ⊕ Base k m ≃ Base k (m+1) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (firstIndex m) (Equiv.refl _))

def firstBlock (k : ℕ) : Unit ⊕ Fin k ≃ Base (k+1) 0 :=
  (firstIndex k).trans (Equiv.emptySum _ _).symm

def lastBlock (k m : ℕ) : Base k m ⊕ Unit ≃ Base (k+1) m :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (lastIndex k))

@[simp] theorem firstCenter_zero :
    firstCenter k m (.inl ()) = .inl 0 := rfl
@[simp] theorem firstCenter_inl (i : Fin m) :
    firstCenter k m (.inr (.inl i)) = .inl i.succ := rfl
@[simp] theorem firstCenter_inr (s : Fin k) :
    firstCenter k m (.inr (.inr s)) = .inr s := rfl
@[simp] theorem firstBlock_zero :
    firstBlock k (.inl ()) = .inr 0 := rfl
@[simp] theorem firstBlock_succ (s : Fin k) :
    firstBlock k (.inr s) = .inr s.succ := rfl
@[simp] theorem lastBlock_last :
    lastBlock k m (.inr ()) = .inr (Fin.last k) := rfl
@[simp] theorem lastBlock_inl (i : Fin m) :
    lastBlock k m (.inl (.inl i)) = .inl i := rfl
@[simp] theorem lastBlock_inr (s : Fin k) :
    lastBlock k m (.inl (.inr s)) = .inr s.castSucc := by
  change Sum.inr ((finSuccEquiv' (Fin.last k)).symm (some s)) = _
  rw [finSuccEquiv'_symm_some_below (Fin.castSucc_lt_last s)]

def weight : Base k m → ℕ := Sum.elim (fun _ => 1) (fun _ => 3)

theorem weight_sum : ∑ i : Base k m, weight i = 3*k + m := by
  simp [weight,Fintype.sum_sum_type,Nat.mul_comm,Nat.add_comm]

theorem weight_system {f : Potentials k m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (i : Base k m) : (system f i).IsHomogeneous (weight i) := by
  cases i with
  | inl i => exact isHomogeneous_X ℂ _
  | inr s => exact (hf s).rename_isHomogeneous

def truncated (f : Potentials (k+1) m) : Base k m → Poly (k+1) m :=
  Sum.elim (fun j => X (.inr j)) (fun s => part f s.castSucc)

theorem weight_truncated {f : Potentials (k+1) m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (i : Base k m) : (truncated f i).IsHomogeneous (weight i) := by
  cases i with
  | inl i => exact isHomogeneous_X ℂ _
  | inr s => exact (hf s.castSucc).rename_isHomogeneous

theorem truncated_eq (f : Potentials (k+1) m) (i : Base k m) :
    system f (lastBlock k m (.inl i)) = truncated f i := by
  cases i <;> simp [system,truncated]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem dWedge_reindex (e : I ≃ J) (p : J → Poly k m) (x : Space k m) (v : I → Space k m) :
    dWedge (p ∘ e) x v = dWedge p x (v ∘ e.symm) := by
  rw [dWedge_apply, dWedge_apply, ← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp

end NcCubic.Paper.Log
