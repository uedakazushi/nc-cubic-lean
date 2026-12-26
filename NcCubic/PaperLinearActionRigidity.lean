/- A linear map inducing the identity on a smooth cubic acts by a
scalar. This test does not presume the matrix is invertible. -/
module
public import NcCubic.PaperLinearActionInterface
public import NcCubic.CubicLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

theorem cubic_prime (F : Equation N ℂ) (hN : 3 ≤ N) : Prime F.form :=
  CubicLocus.prime_cubic (by simpa using hN) F.homogeneous
    ((smooth_iff_isolated F.form).mp F.smooth)

theorem cone_dvd (F : Equation N ℂ) (hN : 3 ≤ N) {p : Form N ℂ}
    (h : ∀ x, eval x F.form = 0 → eval x p = 0) : F.form ∣ p :=
  CubicLocus.dvd_of_vanish_on_cone
    ((Ideal.span_singleton_prime (cubic_prime F hN).ne_zero).mpr (cubic_prime F hN)) h

theorem rigidity (F : Equation N ℂ) (hN : 3 ≤ N) {p : Form N ℂ} {d : ℕ}
    (hd : d < 3) (hp : p.IsHomogeneous d) (h : ∀ x, eval x F.form = 0 → eval x p = 0) :
    p = 0 := by
  by_contra hn
  have he := totalDegree_le_of_dvd_of_isDomain (cone_dvd F hN h) hn
  rw [hp.totalDegree hn,F.homogeneous.totalDegree (cubic_prime F hN).ne_zero] at he
  exact hd.not_ge he

theorem cone_point (F : Equation N ℂ) (hN : 3 ≤ N) :
    ∃ x : Fin N → ℂ, x ≠ 0 ∧ eval x F.form = 0 := by
  by_contra! h
  let i : Fin N := ⟨0,by omega⟩
  apply X_ne_zero (R := ℂ) i
  apply rigidity F hN (by decide : 1 < 3) (isHomogeneous_X _ _)
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  exact (h x hz hx).elim

theorem cross {x y : Fin N → ℂ} {hx : x ≠ 0} {hy : y ≠ 0}
    (he : ambientPoint x hx = ambientPoint y hy) (i j : Fin N) :
    y i * x j = x i * y j := by
  let p : Form N ℂ := C (x j) * X i - C (x i) * X j
  have hp : p.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have h : eval y p = 0 := by
    rw [← mem_ambientPoint _ hy hp,← he,mem_ambientPoint _ _ hp]
    simp [p,mul_comm]
  simp only [p,map_sub,map_mul,eval_C,eval_X] at h
  rw [mul_comm]
  exact sub_eq_zero.mp h

theorem linear_eval (M : Mat N) (x : Fin N → ℂ) (i : Fin N) :
    eval x (linearForm M i) = M.mulVec x i := by
  simp [linearForm,Matrix.mulVec,dotProduct]

theorem diagonal {M : Mat N} (h : ∀ (x : Fin N → ℂ) (i j : Fin N),
    M.mulVec x i * x j = x i * M.mulVec x j) (k : Fin N) :
    M = Matrix.scalar _ (M k k) := by
  have hoff (i j : Fin N) (hne : i ≠ j) : M i j = 0 := by
    simpa [Matrix.mulVec_single_one,Pi.single_apply,hne,hne.symm] using h (Pi.single j 1) i j
  have hd (i : Fin N) : M.mulVec 1 i = M i i := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [hoff i j hj.symm,zero_mul]
    · simp
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [hd] using h 1 i k
  · simp [hoff i j hij,hij]

theorem scalar_on_cone (F : Equation N ℂ) (hN : 3 ≤ N) (M : Mat N)
    (h : ∀ x, ∀ hx : x ≠ 0, eval x F.form = 0 →
      ∃ hy : M.mulVec x ≠ 0, ambientPoint x hx = ambientPoint (M.mulVec x) hy) :
    ∃ u : ℂˣ, M = (scalar N u).val := by
  let k : Fin N := ⟨0,by omega⟩
  have hd : M = Matrix.scalar _ (M k k) := by
    apply diagonal
    intro x i j
    let p := linearForm M i * X j - X i * linearForm M j
    have hp : p.IsHomogeneous 2 := ((linearForm_degree M i).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (linearForm_degree M j))
    have hz : p = 0 := by
      apply rigidity F hN (by decide) hp
      intro y hy
      simp only [p,map_sub,map_mul,linear_eval,eval_X]
      by_cases h0 : y = 0
      · simp [h0]
      obtain ⟨h',he⟩ := h y h0 hy
      exact sub_eq_zero.mpr (cross he i j)
    have he := congrArg (eval x) hz
    simpa only [p,map_sub,map_mul,linear_eval,eval_X,map_zero,sub_eq_zero] using he
  have hn : M k k ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hf⟩ := cone_point F hN
    obtain ⟨hy,-⟩ := h x hx hf
    exact hy (by rw [hd,hz,map_zero,Matrix.zero_mulVec])
  exact ⟨Units.mk0 _ hn,hd⟩

end NcCubic.Paper.LinearAction
