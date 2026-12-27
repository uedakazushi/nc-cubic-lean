/- A quadratic polynomial of rank at least three cannot be the product of
two affine-linear polynomials. We also compute the saturation at the
linear component of the specialized cubic. -/
module
public import NcCubic.PaperFamilyResidualConic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial Module
variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
theorem second_zero {G : MvPolynomial σ ℂ} (hG : G.totalDegree = 1) (i j : σ) :
    pderiv i (pderiv j G) = 0 := by
  have h := sum_homogeneousComponent G
  rw [hG,Finset.sum_range_succ,Finset.sum_range_one,homogeneousComponent_zero] at h
  have hlin : (homogeneousComponent 1 G).IsHomogeneous 1 := homogeneousComponent_mem _ _
  have hconst : (pderiv j (homogeneousComponent 1 G)).IsHomogeneous 0 := hlin.pderiv
  rw [← h,map_add,pderiv_C,zero_add,
    totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hconst),pderiv_C]

theorem rank_sum (M N : Matrix σ σ ℂ) : (M+N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank,Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_product {G H : MvPolynomial σ ℂ} (hG : G.totalDegree = 1) (hH : H.totalDegree = 1) :
    (polar (G * H)).rank ≤ 2 := by
  let v := fun i => eval 0 (pderiv i G)
  let w := fun i => eval 0 (pderiv i H)
  have he : polar (G * H) = Matrix.vecMulVec v w + Matrix.vecMulVec w v := by
    ext i j
    simp only [polar,Matrix.of_apply,pderiv_mul,map_add,second_zero hG,second_zero hH,
      zero_mul,mul_zero,add_zero,zero_add,map_mul,v,w,Matrix.add_apply,Matrix.vecMulVec_apply]
    ring
  rw [he]
  exact (rank_sum _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _)
    (Matrix.rank_vecMulVec_le _ _))

omit [Fintype σ] in
theorem positive {G : MvPolynomial σ ℂ} (hne : G ≠ 0) (hnu : ¬ IsUnit G) :
    0 < G.totalDegree := by
  by_contra! hl
  have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hl)
  have hc : G.coeff 0 ≠ 0 := fun he => hne (by rw [h,he,map_zero])
  exact hnu (h.symm ▸ ((isUnit_iff_ne_zero.mpr hc).map C))

theorem prime_of_rank {Q : MvPolynomial σ ℂ} (hQ : Q.IsHomogeneous 2)
    (hr : 3 ≤ (polar Q).rank) : Prime Q := by
  have hne : Q ≠ 0 := by
    rintro rfl
    have he : polar (0 : MvPolynomial σ ℂ) = 0 := by ext; simp [polar]
    simp [he] at hr
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    apply (hu.map (eval 0)).ne_zero
    rw [eval_zero,constantCoeff_eq]
    exact hQ.coeff_eq_zero (by simp)
  intro G H h
  by_contra! hnu
  have hd := hQ.totalDegree hne
  rw [h] at hd hne hr
  obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp hne
  rw [totalDegree_mul_of_isDomain hg hh] at hd
  have hgpos := positive hg hnu.1
  have hhpos := positive hh hnu.2
  have hle := rank_product (G := G) (H := H) (by omega) (by omega)
  omega

omit [Fintype σ] in
theorem saturation {Q : MvPolynomial σ ℂ} (hQ : Q.IsHomogeneous 2)
    (hp : Prime Q) (t : σ) (p : MvPolynomial σ ℂ) :
    (∃ n : ℕ, X t ^ n * p ∈ Ideal.span {X t * Q}) ↔ p ∈ Ideal.span {Q} := by
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨n,hn⟩
    have hd := (dvd_mul_left Q (X t)).trans hn
    refine (hp.dvd_or_dvd hd).resolve_left fun h => ?_
    have hh := totalDegree_le_of_dvd_of_isDomain (hp.dvd_of_dvd_pow h) (X_ne_zero t)
    rw [hQ.totalDegree hp.ne_zero,totalDegree_X] at hh
    omega
  · intro h
    exact ⟨1,by rw [pow_one]; exact mul_dvd_mul_left _ h⟩

end NcCubic.Paper.Residual
