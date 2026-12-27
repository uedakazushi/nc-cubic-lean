/- Homogeneous prime ideals attached to weighted tuples, and
the recovery of their orbits from homogeneous equations. -/
module
public import NcCubic.PaperFibresGrading

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
variable {k m K M : ℕ}

def ofTuple (x : Values k m) (hx : x ≠ 0) : ProjectiveSpectrum (grading k m) where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (grading k m)
  isPrime := (RingHom.ker_isPrime (eval x)).homogeneousCore
  not_irrelevant_le h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    apply hi
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading k m) (weight_pos i)
      (show X i ∈ grading k m (weight i) from isWeightedHomogeneous_X _ _ _))
    exact (eval_X (f := x) i).symm.trans
      (Ideal.toIdeal_homogeneousCore_le (grading k m) (RingHom.ker (eval x)) hm)

theorem mem_tuple {x : Values k m} {hx : x ≠ 0} {d : ℕ} {g : MvPolynomial (Base k m) ℂ}
    (hg : g ∈ grading k m d) :
    g ∈ (ofTuple x hx).asHomogeneousIdeal ↔ eval x g = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le (grading k m) (RingHom.ker (eval x)) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ h⟩

variable {x y : Values k m} {hx : x ≠ 0} {hy : y ≠ 0}

theorem eq_of_scale {a : ℂ} (ha : a ≠ 0) (h : scale a x = y) :
    ofTuple x hx = ofTuple y hy := by
  subst y
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d g hg
  rw [mem_tuple hg,mem_tuple hg,homogeneous_eval hg,mul_eq_zero]
  simp [ha]

theorem zero_of_zero (h : (ofTuple x hx).asHomogeneousIdeal ≤ (ofTuple y hy).asHomogeneousIdeal)
    (i : Base k m) (hz : x i = 0) : y i = 0 := by
  have hi : X i ∈ grading k m (weight i) := isWeightedHomogeneous_X _ _ _
  simpa only [eval_X] using (mem_tuple hi).mp (h ((mem_tuple hi).mpr (by rw [eval_X,hz])))

/-- Equal weight after raising a pivot coordinate to a suitable power. -/
theorem ratio (h : (ofTuple x hx).asHomogeneousIdeal ≤ (ofTuple y hy).asHomogeneousIdeal)
    (i j : Base k m) (r : ℕ) (hr : r • weight i = weight j) :
    x i ^ r * y j = x j * y i ^ r := by
  let g : MvPolynomial (Base k m) ℂ := C (x i ^ r) * X j - C (x j) * X i ^ r
  have hm : g ∈ grading k m (weight j) := by
    have he : (X i ^ r : MvPolynomial (Base k m) ℂ).IsWeightedHomogeneous weight (weight j) :=
      hr ▸ (isWeightedHomogeneous_X _ _ _).pow _
    exact ((isWeightedHomogeneous_X _ _ j).C_mul _).sub (he.C_mul _)
  have he : eval x g = 0 := by simp [g,mul_comm]
  simpa only [g,map_sub,map_mul,map_pow,eval_X,eval_C,sub_eq_zero] using
    (mem_tuple hm).mp (h ((mem_tuple hm).mpr he))

theorem ratio_div (h : (ofTuple x hx).asHomogeneousIdeal ≤ (ofTuple y hy).asHomogeneousIdeal)
    (i j : Base k m) (r : ℕ) (hr : r • weight i = weight j) (hi : x i ≠ 0) :
    (y i / x i)^r * x j = y j := by
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero r hi),mul_comm (y i^r),mul_comm (y j)]
  exact (ratio h i j r hr).symm

theorem orbit (h : (ofTuple x hx).asHomogeneousIdeal ≤ (ofTuple y hy).asHomogeneousIdeal) :
    ∃ a : ℂ, a ≠ 0 ∧ scale a x = y := by
  suffices he : ∃ a : ℂ, scale a x = y by
    obtain ⟨a,ha⟩ := he
    refine ⟨a,?_,ha⟩
    rintro rfl
    apply hy
    rw [← ha]
    ext i
    simp [scale,zero_pow (weight_pos i).ne']
  by_cases hw : ∃ i : Fin m, x (.inl i) ≠ 0
  · obtain ⟨i,hi⟩ := hw
    refine ⟨y (.inl i) / x (.inl i),funext fun j => ?_⟩
    exact ratio_div h _ j (weight j) (by simp [weight]) hi
  push Not at hw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  rcases j with i | i
  · exact (hj (zero_of_zero h _ (hw i))).elim
  have hi : x (.inr i) ≠ 0 := fun he => hj (zero_of_zero h _ he)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y (.inr i) / x (.inr i)) (by decide : 0 < 3)
  refine ⟨a,?_⟩
  funext j
  rcases j with j | j
  · rw [scale,hw j,mul_zero,zero_of_zero h _ (hw j)]
  · change a^3 * x (.inr j) = _
    rw [ha]
    simpa only [pow_one] using ratio_div h (.inr i) (.inr j) 1 (by simp [weight]) hi

theorem ofTuple_eq : ofTuple x hx = ofTuple y hy ↔ point x hx = point y hy := by
  rw [show point x hx = point y hy ↔ point y hy = point x hx from eq_comm,point_eq]
  exact ⟨fun h => orbit (le_of_eq (congrArg ProjectiveSpectrum.asHomogeneousIdeal h)),
    fun ⟨_,ha,he⟩ => eq_of_scale ha he⟩

end NcCubic.Paper.Fibres.Weighted
