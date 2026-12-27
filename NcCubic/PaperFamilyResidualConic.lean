/- A-v66, Remark pg-zero-restriction-leaf. A direct Bertini argument
for quadrics. At a maximum-rank member of the system every kernel vector
is a common zero, by varying one coefficient at a time. -/
module
public import NcCubic.PaperHessianPencil
public import NcCubic.CubicDifferential
public import NcCubic.CubicLocus
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial Module
open scoped Matrix
variable {σ ι : Type} [Fintype σ] [Fintype ι]

/-- The polar matrix. This normalization is twice the symmetric matrix
of the corresponding quadratic form. -/
def polar (q : MvPolynomial σ ℂ) : Matrix σ σ ℂ :=
  Matrix.of fun i j => eval 0 (pderiv j (pderiv i q))

omit [Fintype σ] in
theorem symmetric (q : MvPolynomial σ ℂ) : (polar q)ᵀ = polar q := by
  ext i j
  simp only [Matrix.transpose_apply,polar,Matrix.of_apply]
  rw [pderiv_comm]

theorem gradient {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous 2)
    (x : σ → ℂ) (i : σ) :
    (polar q *ᵥ x) i = eval x (pderiv i q) := by
  have hlin : (pderiv i q).IsHomogeneous 1 := hq.pderiv
  have he := congrArg (eval x) hlin.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,one_smul] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : (pderiv j (pderiv i q)).IsHomogeneous 0 := hlin.pderiv
  have hc := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hconst)
  change eval 0 (pderiv j (pderiv i q)) * x j = x j * eval x (pderiv j (pderiv i q))
  rw [hc,eval_C,eval_C,mul_comm]

theorem quadratic {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous 2) (x : σ → ℂ) :
    x ⬝ᵥ (polar q *ᵥ x) = 2 * eval x q := by
  simp only [dotProduct,gradient hq]
  simpa [map_sum,map_mul,nsmul_eq_mul] using congrArg (eval x) hq.sum_X_mul_pderiv

theorem isolated {q : MvPolynomial σ ℂ} [DecidableEq σ] (hq : q.IsHomogeneous 2)
    (hd : (polar q).det ≠ 0) (x : σ → ℂ) (hx : ∀ i, eval x (pderiv i q) = 0) :
    x = 0 := by
  by_contra hn
  exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hn,funext fun i =>
    (gradient hq x i).trans (hx i)⟩)

def combination (q : ι → MvPolynomial σ ℂ) (c : ι → ℂ) :=
  ∑ i, C (c i) * q i

omit [Fintype σ] in
theorem degree {q : ι → MvPolynomial σ ℂ} (hq : ∀ i, (q i).IsHomogeneous 2) (c : ι → ℂ) :
    (combination q c).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (hq i).C_mul _

def system (q : ι → MvPolynomial σ ℂ) (c : ι → ℂ) :=
  (polar (combination q c)).mulVecLin

theorem pencil [DecidableEq ι] (q : ι → MvPolynomial σ ℂ) (c : ι → ℂ) (i : ι) (t : ℂ) :
    system q (c + Pi.single i t) = system q c + t • (polar (q i)).mulVecLin := by
  have he : combination q (c + Pi.single i t) = combination q c + C t * q i := by
    simp [combination,Pi.single_apply,add_mul,Finset.sum_add_distrib,apply_ite C,ite_mul]
  ext x a
  simp only [system,he,LinearMap.add_apply,LinearMap.smul_apply,Matrix.mulVecLin_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,polar,Matrix.of_apply,
    map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

theorem exists_regular [DecidableEq σ] (q : ι → MvPolynomial σ ℂ)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hbase : ∀ x, (∀ i, eval x (q i) = 0) → x = 0) :
    ∃ c, (polar (combination q c)).det ≠ 0 := by
  classical
  let r (c : ι → ℂ) := finrank ℂ (system q c).range
  have hb : BddAbove (Set.range r) :=
    ⟨finrank ℂ (σ → ℂ), by rintro _ ⟨c,rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨c,hc⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
  refine ⟨c,fun hd => ?_⟩
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hx
  apply hbase
  intro i
  have hmax (t : ℂ) : finrank ℂ (system q c + t • (polar (q i)).mulVecLin).range ≤
      finrank ℂ (system q c).range := by
    rw [← pencil]
    change r _ ≤ r c
    rw [hc]
    exact le_csSup hb (Set.mem_range_self _)
  obtain ⟨y,hy⟩ := HessianPlane.test_of_maximal _ _ hmax _
    (HessianPlane.first _ _ (u := x) hz)
  change polar (combination q c) *ᵥ y = polar (q i) *ᵥ x at hy
  have he := quadratic (hq i) x
  rw [← hy,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,symmetric,hz,
    zero_dotProduct] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

/-- The homogeneous discriminant of the linear system of conics. -/
def matrices (q : ι → MvPolynomial (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) (MvPolynomial ι ℂ) :=
  Matrix.of fun i j => ∑ a, C (polar (q a) i j) * X a

theorem eval_det (q : ι → MvPolynomial (Fin 3) ℂ) (c : ι → ℂ) :
    eval c (matrices q).det = (polar (combination q c)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,matrices,polar,Matrix.of_apply,combination,
    map_sum,map_mul,eval_X,eval_C,pderiv_mul,pderiv_C,zero_mul,zero_add,mul_zero,add_zero,mul_comm]

theorem homogeneous_det (q : ι → MvPolynomial (Fin 3) ℂ) :
    (matrices q).det.IsHomogeneous 3 := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro e _
  have h := IsHomogeneous.prod Finset.univ (fun i => matrices q (e i) i)
    (fun _ => 1) fun i _ => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  have hp : (∏ i,matrices q (e i) i).IsHomogeneous 3 := by simpa using h
  exact (homogeneousSubmodule ι ℂ 3).toAddSubgroup.zsmul_mem hp _

theorem discriminant (q : ι → MvPolynomial (Fin 3) ℂ)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hbase : ∀ x, (∀ i, eval x (q i) = 0) → x = 0) :
    (matrices q).det ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_regular q hq hbase
  rw [← eval_det] at hc
  exact fun he => hc (by rw [he,map_zero])

theorem general_conic (q : ι → MvPolynomial (Fin 3) ℂ)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hbase : ∀ x, (∀ i, eval x (q i) = 0) → x = 0) :
    CubicLocus.Generically 0 fun c => (polar (combination q c)).det ≠ 0 ∧
      ∀ x, (∀ i, eval x (pderiv i (combination q c)) = 0) → x = 0 := by
  refine CubicLocus.generic_of_homogeneous ?_ (homogeneous_det q)
    (fun h => discriminant q hq hbase (zero_dvd_iff.mp h)) ?_
  · rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  intro c _ hc
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    apply hc
    rw [eval_zero,constantCoeff_eq]
    exact (homogeneous_det q).coeff_eq_zero (by simp)
  · rwa [← eval_det]
  · exact isolated (degree hq c) (by rwa [← eval_det])

end NcCubic.Paper.Residual
