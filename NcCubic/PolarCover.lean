/- The local coordinate vectors generate a unit at each point of the
punctured local spectrum, including the non-closed points. -/
module
public import NcCubic.PolarBaseLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory MvPolynomial Family LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {F : Equation (n+1) ℂ} {φ : Aut (over F)} {p : Tuple (n+1)}

theorem Chart.cover (hp : Chart F φ p) (hN : 3 ≤ n+1)
    (P : Ideal (Local F)) (hP : P.IsPrime) (hn : ¬m F ≤ P) :
    ∃ q : Fin (n+1) → Local F, Parallel (germ F p) q ∧ ∃ i, q i ∉ P := by
  by_contra! h
  apply localize_compl F hn
  rw [← (hP.comap (loc F)).radical]
  apply (radical_iff F _).mpr
  intro x hx hf
  obtain ⟨q,hq,hqx⟩ := chart_at F φ x hx hf
  obtain ⟨i,hi⟩ := exists_ne _ hqx
  have hg := (hp.parallel hN hq.formula).map (B := Local F) (loc F)
  exact ⟨reduce F q i,h (germ F q) hg i,hi⟩

theorem Chart.germ_ne (hp : Chart F φ p) (hN : 3 ≤ n+1) : germ F p ≠ 0 := by
  have := domain F hN
  intro h
  apply hp.nonzero
  funext i
  apply inj F
  exact (congrFun h i).trans (map_zero _).symm

end NcCubic.Paper.Polar
