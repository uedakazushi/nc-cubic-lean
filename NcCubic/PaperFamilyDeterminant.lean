/- A determinant argument for lifting exactness from all closed
fibres, without a flatness or a reducedness condition on the base. -/
module
public import NcCubic.PaperFamilyFibres
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open Matrix
variable {ι τ A K : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  [CommRing A] [Field K]

theorem det_mem_of_stable (S : Submodule A (ι → A)) (T : Matrix ι ι A)
    (ht : ∀ y ∈ S, T *ᵥ y ∈ S) (x : ι → A) (hx : T *ᵥ x ∈ S) : T.det • x ∈ S := by
  have hpow (m : ℕ) : (T^(m+1)) *ᵥ x ∈ S := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec]
      exact ht _ ih
  have h (p : Polynomial A) : (Polynomial.aeval T p) *ᵥ x - p.coeff 0 • x ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,add_mulVec,Polynomial.coeff_add,add_smul,add_sub_add_comm]
      exact S.add_mem hp hq
    | monomial m a =>
      rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
        one_mul,smul_mulVec,Polynomial.coeff_monomial]
      cases m with
      | zero => simp
      | succ m =>
        simpa only [Nat.succ_ne_zero,ite_false,zero_smul,sub_zero] using S.smul_mem a (hpow m)
  have hc := h T.charpoly
  rw [aeval_self_charpoly,zero_mulVec,zero_sub,Submodule.neg_mem_iff] at hc
  rw [det_eq_sign_charpoly_coeff,mul_smul]
  exact S.smul_mem _ hc

theorem generalized_inverse (M : Matrix τ ι K) :
    ∃ D : Matrix ι τ K, M * (1 - D*M) = 0 := by
  let f := M.mulVecLin
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨d,hd⟩ := s.exists_extend
  obtain ⟨D,rfl⟩ := Matrix.toLin'.surjective d
  refine ⟨D,?_⟩
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext
  intro x
  change f x = f (Matrix.toLin' D (f x))
  have hdx : Matrix.toLin' D (f x) = s (f.rangeRestrict x) :=
    DFunLike.congr_fun hd (f.rangeRestrict x)
  rw [hdx]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x)).symm

end NcCubic.Paper.Family
