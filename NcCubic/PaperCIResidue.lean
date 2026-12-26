/- Adjunction on the smooth part of the cone. The ratio defining
the contraction with a volume form does not depend on the choice
of the complementary normal directions. -/
module

public import NcCubic.PaperCIDensity

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module Matrix
variable {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq I] [DecidableEq σ]
    {p : ℕ} (D : Frame I σ p) (G : I → σ → ℂ)
    (v : Fin p → σ → ℂ) (x : σ → ℂ) (b : σ → σ → ℂ)

structure Admissible : Prop where
  independent : LinearIndependent ℂ G
  radial : ∀ i, G i ⬝ᵥ x = 0
  skew : ∀ j k, b k j = - b j k
  tangent : ∀ i j, G i ⬝ᵥ b j = 0

theorem exists_residue (h : Admissible G x b)
    (hv : ∀ i j, G i ⬝ᵥ v j = 0) :
    ∃ c : ℂ, ∀ W, density D W v x b = (pairing G W).det * c := by
  obtain ⟨R,_,hr⟩ := normal D G h.independent
  let T := LinearMap.ker (Matrix.of G).mulVecLin
  obtain ⟨N,hN⟩ := T.exists_isCompl
  let P := T.projection N hN
  have hp (j : σ) : P (b j) = b j :=
    Submodule.projection_apply_of_mem_left hN (funext fun i => h.tangent i j)
  have hq (k : σ) : P (fun j => b j k) = fun j => b j k := by
    rw [show (fun j => b j k) = - b k from funext fun j => h.skew k j,map_neg,hp]
  have hm (i : I) (j : σ) : G i ⬝ᵥ P (δ j) = 0 :=
    congrFun (LinearMap.mem_ker.mp (Submodule.projection_apply_mem hN (δ j))) i
  refine ⟨density D R v x b,fun W => ?_⟩
  rw [density_project D W v x b P hp hq,density_project D R v x b P hp hq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have ht (i : I) (l : Fin 3 ⊕ Fin p) :
      G i ⬝ᵥ (Sum.elim ![x,P (δ j),P (δ k)] v l) = 0 := by
    rcases l with l|l
    · fin_cases l
      · exact h.radial i
      · exact hm i j
      · exact hm i k
    · exact hv i l
  unfold Ω slots
  rw [hr _ ht W,mul_left_comm]

theorem residue_eq {c d : ℂ} (hg : LinearIndependent ℂ G)
    (h : ∀ W, (pairing G W).det * c = (pairing G W).det * d)
    (D : Frame I σ p) : c = d := by
  obtain ⟨R,hr,_⟩ := normal D G hg
  simpa [hr] using h R

end NcCubic.Paper.Adjunction
