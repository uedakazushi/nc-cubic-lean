/- A nonzero test on a maximal-rank fibre. Surjectivity of the affine
differentials lets us prescribe every column except the Euler column.
An arbitrary nonzero Euler entry can be moved into the first row. -/
module
public import NcCubic.PaperFibresCone

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open BlockRank MvPolynomial Matrix Fibres
set_option maxHeartbeats 400000
variable {k m K M p : ℕ} (g : Base k m → Poly K M)
    (x : Space K M) (C : Space K M → Prop) (e : Unit ⊕ Fin p ≃ Base k m)

theorem nonzero_first (hl : ∀ z, ∃ v, C v ∧ dvalues g x v = z)
    (hx : differential (g (e (.inl ()))) x x ≠ 0) :
    ∃ v : Fin p → Space K M, (∀ i, C (v i)) ∧ contracted (g ∘ e) x v ≠ 0 := by
  let z (i : Fin p) : Values k m := fun j => if e.symm j = .inr i then 1 else 0
  choose v hv he using fun i => hl (z i)
  have hd (j : Unit ⊕ Fin p) (i : Fin p) :
      differential (g (e j)) x (v i) = if j = .inr i then 1 else 0 := by
    rw [← dvalues_apply,he]
    simp only [z,Equiv.symm_apply_apply]
  let A : Matrix Unit Unit ℂ := Matrix.of fun _ _ => differential (g (e (.inl ()))) x x
  let B : Matrix (Fin p) Unit ℂ := Matrix.of fun i _ => differential (g (e (.inr i))) x x
  have heq : (Matrix.of fun i j => differential ((g ∘ e) i) x (cons x v j)) =
      Matrix.fromBlocks A 0 B 1 := by
    ext i j
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j <;>
      simp [A,B,hd,Matrix.one_apply]
  refine ⟨v,hv,?_⟩
  rw [contracted_apply,heq,Matrix.det_fromBlocks_zero₁₂,Matrix.det_unique,Matrix.det_one,mul_one]
  exact hx

theorem nonzero_test (hl : ∀ z, ∃ v, C v ∧ dvalues g x v = z)
    (j : Base k m) (hx : differential (g j) x x ≠ 0) :
    ∃ v : Fin p → Space K M, (∀ i, C (v i)) ∧ contracted (g ∘ e) x v ≠ 0 := by
  let σ := Equiv.swap (.inl ()) (e.symm j)
  have h : (σ.trans e) (.inl ()) = j := by simp [σ]
  obtain ⟨v,hv,hd⟩ := nonzero_first g x C (σ.trans e) hl (by rw [h]; exact hx)
  refine ⟨v,hv,?_⟩
  rw [contracted_apply] at hd ⊢
  let A := Matrix.of fun i j => differential ((g ∘ e) i) x (cons x v j)
  change (A.submatrix σ id).det ≠ 0 at hd
  rw [Matrix.det_permute] at hd
  exact right_ne_zero_of_mul hd

theorem nonzero_at (hl : ∀ z, ∃ v, C v ∧ dvalues g x v = z)
    (hg : ∀ i, (g i).IsHomogeneous (weight i))
    (j : Base k m) (hx : eval x (g j) ≠ 0) :
    ∃ v : Fin p → Space K M, (∀ i, C (v i)) ∧ contracted (g ∘ e) x v ≠ 0 := by
  apply nonzero_test g x C e hl j
  rw [differential_euler (hg j)]
  apply mul_ne_zero _ hx
  cases j <;> simp [weight]

end NcCubic.Paper.Log.Sections
