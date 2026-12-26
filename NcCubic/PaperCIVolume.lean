/- Volume with normal vectors, three distinguished arguments and
the remaining tangent vectors. The distinguished slots will receive
the Euler field and the two indices of a bivector. -/
module
public import NcCubic.PaperCIBasis
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module
variable {I σ : Type} [Fintype I] [DecidableEq I]
    {p : ℕ}

abbrev Frame (I σ : Type) (p : ℕ) :=
  Basis (I ⊕ Fin 3 ⊕ Fin p) ℂ (σ → ℂ)

abbrev δ [DecidableEq σ] (a : σ) : σ → ℂ := Pi.single a 1

variable (D : Frame I σ p) (W : I → σ → ℂ) (v : Fin p → σ → ℂ)

def slots (x y z : σ → ℂ) :=
  Sum.elim W (Sum.elim ![x,y,z] v)

def Ω (x y z : σ → ℂ) : ℂ := D.det (slots W v x y z)

theorem Ω_scale (x y z : σ → ℂ) (t : ℂ) :
    Ω D W v (t • x) y z = t * Ω D W v x y z := by
  let i : I ⊕ Fin 3 ⊕ Fin p := .inr (.inl 0)
  have he (u : σ → ℂ) :
      Function.update (slots W v x y z) i u = slots W v u y z := by
    funext j
    rcases j with j|j|j
    · simp [i,slots]
    · fin_cases j <;> simp [i,slots]
    · simp [i,slots]
  unfold Ω
  rw [← he (t • x),D.det.map_update_smul,he]
  rfl

theorem Ω_sum₂ [Fintype σ] (x z b : σ → ℂ) (P : σ → σ → ℂ) :
    (∑ j, b j * Ω D W v x (P j) z) = Ω D W v x (∑ j, b j • P j) z := by
  let i : I ⊕ Fin 3 ⊕ Fin p := .inr (.inl 1)
  have he (u : σ → ℂ) :
      Function.update (slots W v x x z) i u = slots W v x u z := by
    funext j
    rcases j with j|j|j
    · simp [i,slots]
    · fin_cases j <;> simp [i,slots]
    · simp [i,slots]
  unfold Ω
  rw [← he (∑ j, b j • P j),D.det.map_update_sum]
  simp_rw [D.det.map_update_smul,he,smul_eq_mul]

theorem Ω_sum₃ [Fintype σ] (x y b : σ → ℂ) (P : σ → σ → ℂ) :
    (∑ j, b j * Ω D W v x y (P j)) = Ω D W v x y (∑ j, b j • P j) := by
  let i : I ⊕ Fin 3 ⊕ Fin p := .inr (.inl 2)
  have he (u : σ → ℂ) :
      Function.update (slots W v x y x) i u = slots W v x y u := by
    funext j
    rcases j with j|j|j
    · simp [i,slots]
    · fin_cases j <;> simp [i,slots]
    · simp [i,slots]
  unfold Ω
  rw [← he (∑ j, b j • P j),D.det.map_update_sum]
  simp_rw [D.det.map_update_smul,he,smul_eq_mul]

theorem Ω_repeat₂ (x z : σ → ℂ) : Ω D W v x x z = 0 :=
  D.det.map_eq_zero_of_eq _ (i := .inr (.inl 0)) (j := .inr (.inl 1)) rfl (by simp)

theorem Ω_repeat₃ (x z : σ → ℂ) : Ω D W v x z x = 0 :=
  D.det.map_eq_zero_of_eq _ (i := .inr (.inl 0)) (j := .inr (.inl 2)) rfl (by simp)

theorem Ω_horizontal (x y z : σ → ℂ) (i : Fin p) (h : v i = x) :
    Ω D W v x y z = 0 :=
  D.det.map_eq_zero_of_eq _ (i := .inr (.inr i)) (j := .inr (.inl 0)) h (by simp)

theorem Ω_perm (x y z : σ → ℂ) (π : Equiv.Perm (Fin p)) :
    Ω D W (v ∘ π) x y z = Equiv.Perm.sign π • Ω D W v x y z := by
  let τ := Equiv.Perm.sumCongr (1 : Equiv.Perm I)
    (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 3)) π)
  have he : slots W (v ∘ π) x y z = slots W v x y z ∘ τ := by
    funext i
    rcases i with i|i|i <;> rfl
  unfold Ω
  rw [he,D.det.map_perm]
  simp [τ,Equiv.Perm.sign_sumCongr]

def remaining (x y z : σ → ℂ) :
    MultilinearMap ℂ (fun _ : Fin p => σ → ℂ) ℂ :=
  (D.det.toMultilinearMap.currySum W).currySum ![x,y,z]

theorem remaining_apply (x y z : σ → ℂ) :
    remaining D W x y z v = Ω D W v x y z := rfl

end NcCubic.Paper.Adjunction
