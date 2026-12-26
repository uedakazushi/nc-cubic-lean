/- In coordinates adapted to a nonzero entry of the bivector,
only the middle three columns of a determinant remain to be evaluated. -/
module

public import NcCubic.PaperCIResidue

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module Matrix
variable {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq I] [DecidableEq σ]
    {p : ℕ} (D B : Frame I σ p)

def first (B : Frame I σ p) : I → σ → ℂ := columns B ∘ Sum.inl
def last (B : Frame I σ p) : Fin p → σ → ℂ := columns B ∘ Sum.inr ∘ Sum.inr

theorem triple_det (x y z : σ → ℂ) :
    Ω D (first B) (last B) x y z = D.det (columns B) *
      (Matrix.of fun i j => B (.inr (.inl i)) ⬝ᵥ ![x,y,z] j).det := by
  unfold Ω
  rw [volume D B]
  let M := Matrix.of fun i j => B i ⬝ᵥ slots (first B) (last B) x y z j
  have h₁ : M.toBlocks₁₁ = 1 := by
    ext i j
    change B (.inl i) ⬝ᵥ columns B (.inl j) = _
    simp [columns_pair,one_apply]
  have h₂ : M.toBlocks₂₁ = 0 := by
    ext i j
    change B (.inr i) ⬝ᵥ columns B (.inl j) = _
    simp [columns_pair]
  have h₃ : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    change B (.inr (.inl i)) ⬝ᵥ columns B (.inr (.inr j)) = _
    simp [columns_pair]
  have h₄ : M.toBlocks₂₂.toBlocks₂₂ = 1 := by
    ext i j
    change B (.inr (.inr i)) ⬝ᵥ columns B (.inr (.inr j)) = _
    simp [columns_pair,one_apply]
  change _ * M.det = _ * M.toBlocks₂₂.toBlocks₁₁.det
  conv_lhs => rw [← fromBlocks_toBlocks M,h₁,h₂,det_fromBlocks_zero₂₁,det_one,one_mul,
    ← fromBlocks_toBlocks M.toBlocks₂₂,h₃,h₄,det_fromBlocks_zero₁₂,det_one,mul_one]

theorem entry (a j k : σ) (hB : ∀ l, B (.inr (.inl l)) = ![δ a,δ j,δ k] l)
    (x : σ → ℂ) (b : σ → σ → ℂ) (hb : ∀ l, b l a = 0)
    (hs : ∀ i l, b i l = -b l i) :
    density D (first B) (last B) x b = D.det (columns B) * (2 * x a * b j k) := by
  have ht (l : σ) : b a l = 0 := (hs a l).trans (by simp [hb])
  simp only [density,triple_det D B,det_fin_three,Matrix.of_apply,hB,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [δ,single_dotProduct,one_mul,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [Pi.single_apply,ite_mul,mul_ite,hb,ht,hs k j]
  ring

end NcCubic.Paper.Adjunction
