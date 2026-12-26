/- Adjunction is faithful on bivectors in normalized coordinates. -/
module

public import NcCubic.PaperCIIndependent
public import NcCubic.PaperCITriple

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Matrix
variable {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq I] [DecidableEq σ]
    {p : ℕ} {G : I → σ → ℂ} {x : σ → ℂ} {b : σ → σ → ℂ}

theorem detect (D : Frame I σ p) (h : Admissible G x b) {a : σ} (ha : x a ≠ 0)
    (hb : ∀ l, b l a = 0)
    (hz : ∀ v : Fin p → σ → ℂ, (∀ i j, G i ⬝ᵥ v j = 0) →
      ∀ W, density D W v x b = 0) (j k : σ) : b j k = 0 := by
  by_contra hk
  obtain ⟨B,hB,hc⟩ := three_frame D h ha hb hk
  have ht (i : I) (l : Fin p) : G i ⬝ᵥ last B l = 0 := by
    rw [← hB]
    simp [last,columns_pair]
  have he := hz (last B) ht (first B)
  rw [entry D B a j k hc x b hb (fun i l => h.skew l i)] at he
  exact mul_ne_zero (D.isUnit_det (columns B)).ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) ha) hk) he

end NcCubic.Paper.Adjunction
