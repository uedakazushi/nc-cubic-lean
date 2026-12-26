/- The coordinate identities and rank tests in the original projective coordinates. -/
module
public import NcCubic.RatioRank

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open Module LinearMap Matrix MvPolynomial JacobianBlocks CubicLocus
open scoped Classical
variable {N k m : ℕ}

/-- The variables in distinct volume blocks have zero bracket. -/
theorem cross_zero (f : Potentials k m) (s t : Fin k) (hst : s ≠ t) (i j : Fin 3) :
    blockBracket f (X (.inl (s,i))) (X (.inl (t,j))) = 0 := by
  unfold blockBracket sumBracket
  apply Finset.sum_eq_zero
  intro r _
  by_cases hs : s = r
  · subst r
    rw [Jacobian.skew]
    rw [Jacobian.other_variable_central, neg_zero] <;> simp [Ne.symm hst]
  · apply Jacobian.other_variable_central <;> simp [hs]

theorem cyclic12 (f : Potentials k m) (s : Fin k) :
    blockBracket f (X (.inl (s,1))) (X (.inl (s,2))) = pderiv (.inl (s,0)) (part f s) := by
  unfold blockBracket sumBracket
  rw [Finset.sum_eq_single s]
  · simp [Jacobian.bracket, pderiv_X, part]
  · intro t _ ht
    apply Jacobian.other_variable_central <;> simp [Ne.symm ht]
  · simp

theorem cyclic20 (f : Potentials k m) (s : Fin k) :
    blockBracket f (X (.inl (s,2))) (X (.inl (s,0))) = pderiv (.inl (s,1)) (part f s) := by
  unfold blockBracket sumBracket
  rw [Finset.sum_eq_single s]
  · simp [Jacobian.bracket, pderiv_X, part]
  · intro t _ ht
    apply Jacobian.other_variable_central <;> simp [Ne.symm ht]
  · simp

/-- All three signs, the common central variables, and the vanishing
of cross terms, in precisely the same coordinates. -/
def CoordinateIdentities (f : Potentials k m) : Prop :=
  (∀ s, blockBracket f (X (.inl (s,0))) (X (.inl (s,1))) =
    pderiv (.inl (s,2)) (part f s)) ∧
  (∀ s, blockBracket f (X (.inl (s,1))) (X (.inl (s,2))) =
    pderiv (.inl (s,0)) (part f s)) ∧
  (∀ s, blockBracket f (X (.inl (s,2))) (X (.inl (s,0))) =
    pderiv (.inl (s,1)) (part f s)) ∧
  (∀ s t, s ≠ t → ∀ i j, blockBracket f (X (.inl (s,i))) (X (.inl (t,j))) = 0) ∧
  ∀ u g, blockBracket f (X (.inr u)) g = 0

theorem coordinateIdentities (f : Potentials k m) : CoordinateIdentities f :=
  ⟨block_coordinate01 f, cyclic12 f, cyclic20 f, cross_zero f, block_center_central f⟩

theorem generic_original (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    {F : CubicPolynomial N} {p : CoordinateSpace N → Prop}
    (h : Generically (polynomialInBasis F b) (fun x => p (b.equivFun.symm x))) :
    Generically F p := by
  obtain ⟨d,D,hD,⟨x,hx,hD'⟩,hp,hd⟩ := h
  let D' := (polynomialBasisEquiv b).symm D
  have hE (y : Space k m) : eval (b.equivFun.symm y) D' = eval y D := by
    rw [← eval_inBasis]
    exact congrArg (eval y) ((polynomialBasisEquiv b).apply_symm_apply D)
  refine ⟨d,D',?_,⟨b.equivFun.symm x, (eval_inBasis b x F).symm.trans hx,
    (hE x).symm ▸ hD'⟩,?_,?_⟩
  · change (polynomialFromBasis b D).IsHomogeneous d
    unfold polynomialFromBasis
    simpa only [one_mul] using hD.aeval (fun j => ∑ i : Fin N, C (b.repr (Pi.single i 1) j) * X i)
      (fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _)
  · intro z
    obtain ⟨y,rfl⟩ := b.equivFun.symm.surjective z
    rw [hE, ← eval_inBasis]
    intro hy hy'
    obtain ⟨h0,hh⟩ := hp y hy hy'
    exact ⟨b.equivFun.symm.map_ne_zero_iff.mpr h0,hh⟩
  · intro Q hQ
    have e := hd (polynomialInBasis Q b) (fun y hy hy' => by
      rw [eval_inBasis]
      exact hQ (b.equivFun.symm y) ((eval_inBasis b y F).symm.trans hy) (by rwa [hE]))
    exact (map_dvd_iff (polynomialBasisEquiv b)).mp e

def coneMatrix (F : CubicPolynomial N) (P : Trivector N) (z : CoordinateSpace N) :=
  Matrix.of fun l j => eval z (contractionCoefficients F P j l)

def ratioMatrix (F : CubicPolynomial N) (P : Trivector N) (z : CoordinateSpace N) (i : Fin N) :=
  Matrix.of fun l j => eval z (eulerWedge2 (contractionCoefficients F P) i j l) / z i ^ 3

def RanksAt (F : CubicPolynomial N) (P : Trivector N) (r : ℕ) (z : CoordinateSpace N) : Prop :=
  (coneMatrix F P z).rank = r ∧ ∀ i, z i ≠ 0 → (ratioMatrix F P z i).rank = r

theorem generic_ranks {F : CubicPolynomial N} {P : Trivector N}
    {b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)} {f : Potentials k m}
    (hN : 5 ≤ N) (hF : F.IsHomogeneous 3) (hiso : HasIsolatedGradientZero F)
    (hkm : N = 3 * k + m) (hf : ∀ s, (f s).IsHomogeneous 3) (hp : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) :
    Generically 0 (RanksAt F P (2*k)) ∧ Generically F (RanksAt F P (2*k)) := by
  obtain ⟨ha,hx⟩ := generic_in_basis hN hF hiso hkm b hf hsum
  have H (x : Space k m) (h0 : x ≠ 0) (hr : RegularAt (polynomialInBasis F b) x) :
      RanksAt F P (2*k) (b.equivFun.symm x) := by
    obtain ⟨e1,e2⟩ := regular_ranks h0 hr
    constructor
    · have h : coneMatrix F P (b.equivFun.symm x) = coeffMatrix (coneSharp b F x) :=
        Matrix.ext fun l j => (coneSharp_entry hp hsum x j l).symm
      rw [h, rank_coeffMatrix, rank_coneSharp, e1]
    · intro i hi
      have h : ratioMatrix F P (b.equivFun.symm x) i = coeffMatrix (chartSharp b F x i) :=
        Matrix.ext fun l j => (chartSharp_entry hp hsum x i j l hi).symm
      rw [h, rank_coeffMatrix, rank_chartSharp _ _ _ _ hi, e2]
  constructor
  · apply generic_original b
    rw [show polynomialInBasis (0 : CubicPolynomial N) b = 0 from map_zero (polynomialBasisEquiv b)]
    exact ha.mono (fun x _ => H x)
  · exact generic_original b (hx.mono (fun x _ => H x))

end NcCubic.BlockRank
