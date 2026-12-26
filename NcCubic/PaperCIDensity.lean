/- The numerator of the residue: contract the volume with the radial
field and a lift of the bivector. The result is unchanged by the
addition of terms with a radial factor. -/
module

public import NcCubic.PaperCIVolume
public import Mathlib.LinearAlgebra.Projection

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module
variable {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq I] [DecidableEq σ]
    {p : ℕ} (D : Frame I σ p) (W : I → σ → ℂ) (v : Fin p → σ → ℂ)
    (x : σ → ℂ) (b : σ → σ → ℂ)

def density : ℂ := ∑ j, ∑ k, b j k * Ω D W v x (δ j) (δ k)

theorem expansion (u : σ → ℂ) : ∑ j, u j • δ j = u := by
  ext i
  simp [δ,Finset.sum_apply,Pi.single_apply]

theorem density_radial (u w : σ → ℂ) :
    density D W v x (fun j k => b j k + x j * u k + w j * x k) = density D W v x b := by
  have hu : (∑ j, ∑ k, x j * u k * Ω D W v x (δ j) (δ k)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp_rw [mul_comm (x _) (u k),mul_assoc,← Finset.mul_sum]
    rw [Ω_sum₂,expansion,Ω_repeat₂,mul_zero]
  have hw : (∑ j, ∑ k, w j * x k * Ω D W v x (δ j) (δ k)) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [Ω_sum₃,expansion,Ω_repeat₃,mul_zero]
  simp only [density,add_mul,Finset.sum_add_distrib,hu,hw,add_zero]

theorem density_scale (s t : ℂ) :
    density D W v (t • x) (fun j k => s * b j k) = (s * t) * density D W v x b := by
  simp only [density,Ω_scale,Finset.mul_sum]
  congr 1
  ext j
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem density_skew (π : Equiv.Perm (Fin p)) :
    density D W (v ∘ π) x b = Equiv.Perm.sign π • density D W v x b := by
  simp [density,Ω_perm,Finset.smul_sum,mul_smul_comm]

theorem density_horizontal (i : Fin p) (h : v i = x) :
    density D W v x b = 0 := by
  simp [density,Ω_horizontal D W v x _ _ i h]

theorem density_project (P : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))
    (hp : ∀ j, P (b j) = b j) (hq : ∀ k, P (fun j => b j k) = fun j => b j k) :
    density D W v x b = ∑ j, ∑ k, b j k * Ω D W v x (P (δ j)) (P (δ k)) := by
  have he (u : σ → ℂ) : ∑ j, u j • P (δ j) = P u := by
    conv_rhs => rw [← expansion u]
    simp only [map_sum,map_smul]
  calc
    _ = ∑ j, ∑ k, b j k * Ω D W v x (δ j) (P (δ k)) := by
      unfold density
      apply Finset.sum_congr rfl
      intro j _
      rw [Ω_sum₃,Ω_sum₃,he,hp,expansion]
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_comm (f := fun j k =>
        b j k * Ω D W v x (P (δ j)) (P (δ k)))]
      apply Finset.sum_congr rfl
      intro k _
      rw [Ω_sum₂,Ω_sum₂,he,hq,expansion]

end NcCubic.Paper.Adjunction
