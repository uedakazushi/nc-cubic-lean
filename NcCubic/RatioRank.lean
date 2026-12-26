/- Coordinate matrices of contractions on the cone and on ratio charts. -/
module
public import NcCubic.TangentRank
public import NcCubic.Divergence
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open Module LinearMap Matrix MvPolynomial ProjectiveRank
open scoped Classical

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Pushforward along a linear map. -/
def pushSharp (L : V →ₗ[ℂ] W) (q : Dual ℂ V →ₗ[ℂ] V) :=
  L.comp (q.comp L.dualMap)

theorem push_rank_injective (L : V →ₗ[ℂ] W) (hL : Function.Injective L)
    (q : Dual ℂ V →ₗ[ℂ] V) :
    finrank ℂ (pushSharp L q).range = finrank ℂ q.range := by
  unfold pushSharp
  rw [range_comp, range_comp_of_range_eq_top _
    (range_eq_top.mpr (dualMap_surjective_of_injective hL)),
    ← (Submodule.equivMapOfInjective L hL _).finrank_eq]

theorem push_rank (L : V →ₗ[ℂ] W) (K : Submodule ℂ V) (hL : L.ker = K)
    (q : Dual ℂ V →ₗ[ℂ] V) :
    finrank ℂ (pushSharp L q).range = finrank ℂ (quotientSharp q K).range := by
  let D := K.liftQ L hL.ge
  have hinj : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot L hL.ge hL.le)
  have h : pushSharp L q = pushSharp D (quotientSharp q K) := by
    ext φ
    rfl
  rw [h, push_rank_injective D hinj]

end

variable {N k m : ℕ}

/-- Matrix convention: the bracket {zⱼ,zₗ} is in row l and column j. -/
def coeffMatrix (q : Dual ℂ (CoordinateSpace N) →ₗ[ℂ] CoordinateSpace N) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of fun l j => q (coordinateCovector j) l

theorem rank_coeffMatrix (q : Dual ℂ (CoordinateSpace N) →ₗ[ℂ] CoordinateSpace N) :
    (coeffMatrix q).rank = finrank ℂ q.range := by
  let E := dotProductEquiv ℂ (Fin N)
  have h : (coeffMatrix q).mulVecLin = q.comp E.toLinearMap := by
    apply (Pi.basisFun ℂ (Fin N)).ext
    intro j
    rw [Pi.basisFun_apply, mulVecLin_apply, mulVec_single_one, LinearMap.comp_apply]
    have he : E.toLinearMap (Pi.single j 1) = coordinateCovector j := by
      apply LinearMap.ext
      intro v
      change Pi.single j (1 : ℂ) ⬝ᵥ v = v j
      rw [single_dotProduct, one_mul]
    rw [he]
    rfl
  rw [Matrix.rank, h, range_comp_of_range_eq_top _ E.range]

/-- Differential at z of the tuple of all ratios zⱼ/zᵢ. -/
def ratiosD (z : CoordinateSpace N) (i : Fin N) :
    CoordinateSpace N →ₗ[ℂ] CoordinateSpace N :=
  (z i ^ 2)⁻¹ • (z i • LinearMap.id - (coordinateCovector i).smulRight z)

theorem ratiosD_apply (z : CoordinateSpace N) (i : Fin N) (v : CoordinateSpace N) (j : Fin N) :
    ratiosD z i v j = (z i ^ 2)⁻¹ * (z i * v j - v i * z j) := rfl

theorem ker_ratiosD {z : CoordinateSpace N} {i : Fin N} (hi : z i ≠ 0) :
    (ratiosD z i).ker = ℂ ∙ z := by
  ext v
  rw [mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v i / z i, ?_⟩
    ext j
    have e := congrFun h j
    rw [ratiosD_apply, Pi.zero_apply, mul_eq_zero, or_iff_right
      (inv_ne_zero (pow_ne_zero 2 hi)), sub_eq_zero] at e
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi, ← e, mul_comm]
  · rintro ⟨a,rfl⟩
    ext j
    rw [ratiosD_apply, Pi.zero_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

variable (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N))

theorem eval_inBasis (x : Space k m) (F : CubicPolynomial N) :
    eval x (polynomialInBasis F b) = eval (b.equivFun.symm x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [polynomialInBasis]
  | add _ _ hp hq => simp only [polynomialInBasis, map_add] at *; rw [hp, hq]
  | mul_X _ i hp =>
    simp only [polynomialInBasis, map_mul, aeval_X, map_sum, eval_C, eval_X] at *
    rw [hp, Basis.equivFun_symm_apply, Finset.sum_apply]
    simp [mul_comm]

theorem differential_inBasis_X (x : Space k m) (i : Fin N) :
    differential (polynomialInBasis (X i) b) x =
    b.equivFun.symm.toLinearMap.dualMap (coordinateCovector i) := by
  apply LinearMap.ext
  intro v
  change (fun j => eval x (pderiv j (polynomialInBasis (X i) b))) ⬝ᵥ v =
    (b.equivFun.symm v) i
  rw [Basis.equivFun_symm_apply, Finset.sum_apply]
  simp [pderiv_X, Pi.single_apply, polynomialInBasis,
    dotProduct, apply_ite, mul_comm]

def coneSharp (F : CubicPolynomial N) (x : Space k m) :=
  pushSharp b.equivFun.symm.toLinearMap (sharp m (grad (polynomialInBasis F b) x))

def chartSharp (F : CubicPolynomial N) (x : Space k m) (i : Fin N) :=
  pushSharp (ratiosD (b.equivFun.symm x) i) (coneSharp b F x)

theorem rank_coneSharp (F : CubicPolynomial N) (x : Space k m) :
    finrank ℂ (coneSharp b F x).range =
    finrank ℂ (sharp m (grad (polynomialInBasis F b) x)).range :=
  push_rank_injective _ b.equivFun.symm.injective _

theorem rank_chartSharp (F : CubicPolynomial N) (x : Space k m) (i : Fin N)
    (hi : b.equivFun.symm x i ≠ 0) :
    finrank ℂ (chartSharp b F x i).range =
    finrank ℂ (ambientSharp (polynomialInBasis F b) x).range := by
  let L := (ratiosD (b.equivFun.symm x) i).comp b.equivFun.symm.toLinearMap
  have hker : L.ker = ℂ ∙ x := by
    unfold L
    rw [ker_comp, ker_ratiosD hi]
    ext v
    rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    simp only [LinearEquiv.coe_coe, ← map_smul, EmbeddingLike.apply_eq_iff_eq]
  exact push_rank L _ hker _

variable {b} {F : CubicPolynomial N} {P : Trivector N} {f : Potentials k m}

theorem coneSharp_entry (hp : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) (x : Space k m) (i j : Fin N) :
    coneSharp b F x (coordinateCovector i) j =
      eval (b.equivFun.symm x) (contractionCoefficients F P i j) := by
  have h := congrArg (eval x) (normalForm_bracket_covariance F P b f hp hsum (X i) (X j))
  rw [JacobiCriterion.bracket_coordinates, eval_inBasis, eval_blockBracket hsum,
    differential_inBasis_X, differential_inBasis_X] at h
  exact h.symm

theorem ratiosD_dual (z : CoordinateSpace N) (i j : Fin N) :
    (ratiosD z i).dualMap (coordinateCovector j) =
      (z i ^ 2)⁻¹ • (z i • coordinateCovector j - z j • coordinateCovector i) := by
  apply LinearMap.ext
  intro v
  change ratiosD z i v j = (z i ^ 2)⁻¹ * (z i * v j - z j * v i)
  rw [ratiosD_apply, mul_comm (v i)]

theorem chartSharp_entry (hp : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) (x : Space k m) (i j l : Fin N)
    (hi : b.equivFun.symm x i ≠ 0) :
    chartSharp b F x i (coordinateCovector j) l =
      eval (b.equivFun.symm x) (eulerWedge2 (contractionCoefficients F P) i j l) /
        (b.equivFun.symm x i)^3 := by
  have hself : contractionCoefficients F P i i = 0 := by
    have e := contraction_skew F P i i
    exact neg_eq_self.mp e.symm
  unfold chartSharp pushSharp
  change ratiosD _ _ (coneSharp b F x ((ratiosD _ _).dualMap (coordinateCovector j))) l = _
  simp only [ratiosD_dual, ratiosD_apply, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, coneSharp_entry hp hsum, hself, map_zero, eulerWedge2, map_add, map_mul,
    eval_X]
  rw [contraction_skew F P i j, map_neg]
  field_simp
  ring

end NcCubic.BlockRank
