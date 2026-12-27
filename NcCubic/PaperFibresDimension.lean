/- Krull dimension of the weighted base. The coordinate primes
give a full flag. The cone vertex bounds every flag from above. -/
module
public import NcCubic.PaperFibresOrder
public import NcCubic.JoinHeight

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry TopologicalSpace MvPolynomial Log Order
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {k m n : ℕ} (e : Base k m ≃ Fin (n+1))

def truncateAt (r : Fin (n+1)) : Base k m → MvPolynomial (Base k m) ℂ :=
  fun i => if e i < r then 0 else X i

def coordinatePrime (r : Fin (n+1)) : Points k m where
  asHomogeneousIdeal :=
    (RingHom.ker (aeval (truncateAt e r)).toRingHom).homogeneousCore (grading k m)
  isPrime := (RingHom.ker_isPrime (aeval (truncateAt e r)).toRingHom).homogeneousCore
  not_irrelevant_le h := by
    let i := e.symm r
    have hi := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading k m) (weight_pos i)
      (show X i ∈ grading k m (weight i) from isWeightedHomogeneous_X _ _ _))
    have he : aeval (truncateAt e r) (X i) = 0 :=
      Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval (truncateAt e r)).toRingHom) hi
    simp [truncateAt,i,X_ne_zero] at he

theorem truncate_comp {r s : Fin (n+1)} (h : r ≤ s) :
    (aeval (truncateAt e s)).comp (aeval (truncateAt e r)) = aeval (truncateAt e s) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  by_cases ht : e i < r
  · rw [truncateAt,ite_eq_left ht,map_zero,aeval_X,truncateAt,ite_eq_left (ht.trans_le h)]
  · rw [truncateAt,ite_eq_right ht]

theorem coordinate_strict : StrictMono (coordinatePrime e) := by
  intro r s h
  refine lt_of_le_not_ge (Ideal.homogeneousCore_mono (grading k m) ?_) ?_
  · intro f hf
    change aeval (truncateAt e r) f = 0 at hf
    change aeval (truncateAt e s) f = 0
    have he := DFunLike.congr_fun (truncate_comp e h.le) f
    rw [AlgHom.comp_apply,hf,map_zero] at he
    exact he.symm
  · intro hl
    let i := e.symm r
    have hi : X i ∈ (coordinatePrime e s).asHomogeneousIdeal :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem
        (x := X i) (𝒜 := grading k m) ⟨weight i,isWeightedHomogeneous_X _ _ _⟩
        (I := RingHom.ker (aeval (truncateAt e s)).toRingHom)
        (show aeval (truncateAt e s) (X i) = 0 by simp [truncateAt,i,h])
    have he : aeval (truncateAt e r) (X i) = 0 :=
      Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval (truncateAt e r)).toRingHom) (hl hi)
    simp [truncateAt,i,X_ne_zero] at he

theorem dimension (hc : m+k = n+1) :
    topologicalKrullDim (scheme k m) = n := by
  have hcard : Nat.card (Base k m) = n+1 := by simp [Base,hc]
  let b : Base k m ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simpa using hcard)
  have : Nonempty (Points k m) := ⟨coordinatePrime b 0⟩
  rw [topological_eq]
  apply Join.eq_nat_of_add_eq (m := 1)
  apply le_antisymm
  · have hi := krullDim_le_of_strictMono _ (conePrime_strict k m)
    rw [krullDim_WithTop] at hi
    have he : krullDim (Cone k m) = ((n+1 : ℕ) : WithBot ℕ∞) := by
      rw [← hcard]
      exact Stacks.MvPolynomial.ringKrullDim_mvPolynomial ℂ _
    simpa only [Nat.cast_one,he] using hi
  · have hd := LTSeries.length_le_krullDim (LTSeries.mk n _ (coordinate_strict b))
    rw [LTSeries.mk_length] at hd
    rw [Nat.cast_add]
    exact add_le_add_left hd _

end NcCubic.Paper.Fibres.Weighted
