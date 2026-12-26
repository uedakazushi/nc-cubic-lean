/- Detecting linear independence of polynomial columns over an arbitrary
ring from the residue fields. This includes families with nilpotents. -/
module
public import NcCubic.PaperFamilyEquation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial Matrix
variable {A : Type*} [CommRing A]
  {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- A matrix with independent columns in every closed fibre has independent
columns over the base, even if the base ring is nonreduced. The adjugate
argument avoids drawing conclusions from pointwise vanishing of scalars. -/
theorem matrix_kernel_of_fibres (M : Matrix τ ι A)
    (hf : ∀ I : Ideal A, I.IsMaximal → ∀ v : ι → A ⧸ I,
      (M.map (Ideal.Quotient.mk I)) *ᵥ v = 0 → v = 0)
    (x : ι → A) (hx : M *ᵥ x = 0) : x = 0 := by
  classical
  by_contra hx0
  let L := (LinearMap.id : A →ₗ[A] A).smulRight x
  have hl : L.ker ≠ ⊤ := by
    intro he
    apply hx0
    simpa [L] using DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) (1 : A)
  obtain ⟨I,hI,hLI⟩ := Ideal.exists_le_maximal L.ker hl
  let := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have hk : (Matrix.toLin' (M.map φ)).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    exact hf I hI
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  obtain ⟨D,rfl⟩ := Matrix.toLin'.surjective g
  have had : D * M.map φ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    exact hg
  choose C hC using fun i j => Ideal.Quotient.mk_surjective (I:=I) (D i j)
  let T := Matrix.of C
  have hT : T.map φ = D := Matrix.ext hC
  have hdet : φ (T * M).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hT, had, Matrix.det_one]
  have hz : (T * M).det ∈ L.ker := by
    change (T * M).det • x = 0
    rw [← Matrix.one_mulVec x, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact one_ne_zero (hdet.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hLI hz)))

variable {σ : Type*}

/-- The matrix of polynomial columns has finitely many relevant rows even
for an arbitrary set of variables. -/
theorem polynomial_kernel_of_fibres (v : ι → MvPolynomial σ A)
    (hf : ∀ I : Ideal A, I.IsMaximal → ∀ x : ι → A ⧸ I,
      (∑ i, C (x i) * MvPolynomial.map (Ideal.Quotient.mk I) (v i)) = 0 → x = 0)
    (x : ι → A) (hx : (∑ i, C (x i) * v i) = 0) : x = 0 := by
  classical
  let s := Finset.univ.biUnion fun i => (v i).support
  let M : Matrix s ι A := Matrix.of fun d i => (v i).coeff d.val
  apply matrix_kernel_of_fibres M _ x
  · funext d
    have h := congrArg (fun p : MvPolynomial σ A => p.coeff d.val) hx
    simp only [coeff_sum,coeff_C_mul] at h
    change ∑ i, (v i).coeff d.val * x i = 0
    simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_comm] using h
  · intro I hI y hy
    apply hf I hI y
    apply MvPolynomial.ext
    intro d
    rw [coeff_sum]
    by_cases hd : d ∈ s
    · have h := congrFun hy ⟨d,hd⟩
      change ∑ i, Ideal.Quotient.mk I ((v i).coeff d) * y i = 0 at h
      simp only [coeff_C_mul,coeff_map]
      simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_comm] using h
    · apply Finset.sum_eq_zero
      intro i hi
      have hn : (v i).coeff d = 0 := by
        by_contra h
        exact hd (Finset.mem_biUnion.mpr ⟨i,hi,mem_support_iff.mpr h⟩)
      rw [coeff_C_mul, coeff_map, hn, map_zero, mul_zero]

/-- Nonvanishing of each closed fibre is enough for genuine cancellation.
In particular this does not require A to be reduced or an integral domain. -/
theorem mul_injective_of_fibres (F : MvPolynomial σ A)
    (hf : ∀ I : Ideal A, I.IsMaximal → MvPolynomial.map (Ideal.Quotient.mk I) F ≠ 0) :
    Function.Injective (fun p => F*p) := by
  classical
  suffices H : ∀ p : MvPolynomial σ A, F * p = 0 → p = 0 by
    intro p q he
    exact sub_eq_zero.mp (H (p-q) (by rw [mul_sub]; exact sub_eq_zero.mpr he))
  intro p hp
  let v := fun i : p.support => F * monomial i.val 1
  let x := fun i : p.support => p.coeff i.val
  have hx : ∑ i, C (x i) * v i = 0 := by
    calc
      _ = F * ∑ i : p.support, monomial i.val (p.coeff i.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show v i = F * monomial i.val 1 from rfl, mul_left_comm, C_mul_monomial, mul_one]
      _ = F * p := by rw [Finset.sum_coe_sort p.support (fun i => monomial i (p.coeff i))]; exact congrArg (F * ·) p.as_sum.symm
      _ = 0 := hp
  have hf' (I : Ideal A) (hI : I.IsMaximal) (y : p.support → A ⧸ I)
      (hy : ∑ i, C (y i) * MvPolynomial.map (Ideal.Quotient.mk I) (v i) = 0) : y = 0 := by
    let := Ideal.Quotient.field I
    have hsum : MvPolynomial.map (Ideal.Quotient.mk I) F *
        (∑ i, monomial i.val (y i)) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ hy
      apply Finset.sum_congr rfl
      intro i _
      rw [show v i = F * monomial i.val 1 from rfl, map_mul, map_monomial, map_one,
        mul_left_comm (C _), C_mul_monomial, mul_one]
    have hz := (mul_eq_zero.mp hsum).resolve_left (hf I hI)
    funext i
    have hi := congrArg (fun q : MvPolynomial σ (A ⧸ I) => q.coeff i.val) hz
    simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using hi
  have hz := polynomial_kernel_of_fibres v hf' x hx
  apply MvPolynomial.ext
  intro i
  by_cases hi : i ∈ p.support
  · exact congrFun hz ⟨i,hi⟩
  · exact not_ne_iff.mp (mt mem_support_iff.mpr hi)


theorem Equation.mul_injective {N : ℕ} (F : Equation N A) (hN : 0 < N) :
    Function.Injective (fun p => F.form * p) := by
  apply mul_injective_of_fibres
  intro I hI
  let := Ideal.Quotient.field I
  exact (F.base (Ideal.Quotient.mk I)).form_ne hN

end NcCubic.Paper.Family
