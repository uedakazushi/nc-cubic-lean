/- Scheme of the square of a contracted trivector, in arbitrary block bases. -/
module

public import NcCubic.PaperBlocksIdeal
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NcCubic.Paper.Blocks
open MvPolynomial Module exteriorPower

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of `ι_α P` on `a,b`, linear in `α`. -/
def contraction (P : ⋀[ℂ]^3 W) (a b : Dual ℂ W) : Dual ℂ (Dual ℂ W) :=
  (LinearMap.applyₗ P).comp ((pairingDual ℂ W 3).comp
    ((ιMulti ℂ 3).toMultilinearMap.toLinearMap ![0,a,b] 0))

theorem contraction_apply (P : ⋀[ℂ]^3 W) (a b α : Dual ℂ W) :
    contraction P a b α = pairingDual ℂ W 3 (ιMulti ℂ 3 ![α,a,b]) P := by
  have h : Function.update ![(0 : Dual ℂ W),a,b] 0 α = ![α,a,b] := by
    funext i
    fin_cases i <;> rfl
  change pairingDual ℂ W 3 (ιMulti ℂ 3 (Function.update ![0,a,b] 0 α)) P = _
  rw [h]

/-- The six (2,2)-shuffles of an alternating two-form with itself,
combined in three equal pairs. -/
def square {R : Type*} [CommRing R] (q : Dual ℂ W → Dual ℂ W → R)
    (a b c d : Dual ℂ W) : R :=
  2 * (q a b * q c d - q a c * q b d + q a d * q b c)

/-- Intrinsic test with all four arguments. -/
def vanishes (P : ⋀[ℂ]^3 W) (α : Dual ℂ W) : Prop :=
  ∀ a b c d : Dual ℂ W, square (fun u v => contraction P u v α) a b c d = 0

variable (e : Basis (ι × Fin 3) ℂ W) (P : ⋀[ℂ]^3 W)

/-- Universal linear contraction on the affine space of covectors. -/
def lin (a b : Dual ℂ W) : Coord ι :=
  ∑ i, X i * C (contraction P a b (e.dualBasis i))

def wedgeIdeal : Ideal (Coord ι) :=
  Ideal.span {p | ∃ a b c d : Dual ℂ W, p = square (lin e P) a b c d}

theorem eval_lin (α a b : Dual ℂ W) :
    eval (fun i => α (e i)) (lin e P a b) = contraction P a b α := by
  have h := congrArg (contraction P a b) (e.dualBasis.sum_repr α)
  simpa only [lin, map_sum, map_mul, eval_X, eval_C, map_smul, smul_eq_mul,
    Basis.dualBasis_repr] using h

theorem eval_square (α a b c d : Dual ℂ W) :
    eval (fun i => α (e i)) (square (lin e P) a b c d) =
    square (fun u v => contraction P u v α) a b c d := by
  simp only [square, map_mul, map_sub, map_add, map_ofNat, eval_lin]

theorem eval_zero_iff (α : Dual ℂ W) :
    wedgeIdeal e P ≤ RingHom.ker (eval (fun i => α (e i))) ↔ vanishes P α := by
  constructor
  · intro h a b c d
    rw [← eval_square e, ← RingHom.mem_ker]
    exact h (Ideal.subset_span ⟨a,b,c,d,rfl⟩)
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨a,b,c,d,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_square]
    exact h a b c d

theorem poly_ext {p q : Coord ι} (h : ∀ α : Dual ℂ W,
    eval (fun i => α (e i)) p = eval (fun i => α (e i)) q) : p = q := by
  apply MvPolynomial.funext
  intro x
  simpa using h (e.constr ℂ x)

/-- Form of the tensor after a basis is chosen independently on each block. -/
def weighted (w : ι → ℂ) : ⋀[ℂ]^3 W :=
  ∑ s, w s • ιMulti ℂ 3 (fun i => e (s, i))

variable (w : ι → ℂ)

/-- A determinant for the restriction to one block. -/
def det3 (s : ι) (α a b : Dual ℂ W) : ℂ :=
  (Matrix.of (fun i j : Fin 3 => (![α,a,b] j) (e (s,i)))).det

omit [DecidableEq ι] in
theorem contraction_weighted (a b α : Dual ℂ W) :
    contraction (weighted e w) a b α = ∑ s, w s * det3 e s α a b := by
  simp only [contraction_apply, weighted, map_sum, map_smul, smul_eq_mul,
    pairingDual_ιMulti_ιMulti, det3]

def next (i : Fin 3) : Fin 3 := ![1,2,0] i
def last (i : Fin 3) : Fin 3 := ![2,0,1] i

theorem contraction_cyclic (s : ι) (i : Fin 3) (α : Dual ℂ W) :
    contraction (weighted e w) (e.dualBasis (s, next i)) (e.dualBasis (s, last i)) α =
      w s * α (e (s,i)) := by
  rw [contraction_weighted, Finset.sum_eq_single s]
  · unfold det3
    rw [Matrix.det_fin_three]
    fin_cases i <;> simp [next,last]
  · intro t _ ht
    unfold det3
    rw [Matrix.det_fin_three]
    simp [ht]
  · simp

theorem contraction_cross (s t : ι) (h : s ≠ t) (i j : Fin 3) (α : Dual ℂ W) :
    contraction (weighted e w) (e.dualBasis (s,i)) (e.dualBasis (t,j)) α = 0 := by
  rw [contraction_weighted]
  apply Finset.sum_eq_zero
  intro u _
  unfold det3
  rw [Matrix.det_fin_three]
  by_cases hu : u = s
  · subst u
    simp [h]
  · simp [hu]

theorem lin_cyclic (s : ι) (i : Fin 3) :
    lin e (weighted e w) (e.dualBasis (s, next i)) (e.dualBasis (s, last i)) =
      C (w s) * X (s,i) := by
  apply poly_ext e
  intro α
  rw [eval_lin, contraction_cyclic, map_mul, eval_C, eval_X]

theorem lin_cross (s t : ι) (h : s ≠ t) (i j : Fin 3) :
    lin e (weighted e w) (e.dualBasis (s,i)) (e.dualBasis (t,j)) = 0 := by
  apply poly_ext e
  intro α
  rw [eval_lin, contraction_cross e w s t h, map_zero]

theorem mixed_le_wedge (hw : ∀ s, w s ≠ 0) :
    mixedIdeal ι ≤ wedgeIdeal e (weighted e w) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨s,i⟩,⟨t,j⟩,h,rfl⟩
  have hu : IsUnit (C (2 * w s * w t) : Coord ι) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (hw s)) (hw t))).map C
  apply ((wedgeIdeal e (weighted e w)).unit_mul_mem_iff_mem hu).mp
  refine Ideal.subset_span ⟨e.dualBasis (s,next i), e.dualBasis (s,last i),
      e.dualBasis (t,next j), e.dualBasis (t,last j), ?_⟩
  simp only [square, lin_cyclic, lin_cross e w s t h, map_mul, map_ofNat]
  ring


/-- The copy of the dual of the s-th summand inside the dual of W. -/
def dualPlane (s : ι) : Submodule ℂ (Dual ℂ W) where
  carrier := {α | ∀ t, t ≠ s → ∀ i, α (e (t,i)) = 0}
  add_mem' := by
    intro a b ha hb t ht i
    rw [LinearMap.add_apply, ha t ht i, hb t ht i, zero_add]
  zero_mem' := by intro t _ i; rfl
  smul_mem' := by
    intro c a ha t ht i
    rw [LinearMap.smul_apply, ha t ht i, smul_zero]

omit [DecidableEq ι] [Fintype ι] in
theorem mem_dualPlane (s : ι) (α : Dual ℂ W) :
    α ∈ dualPlane e s ↔ ∀ t, t ≠ s → ∀ i, α (e (t,i)) = 0 := Iff.rfl

def dualPlaneEquiv (s : ι) : (dualPlane e s) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun α i := (α : Dual ℂ W) (e (s,i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨e.constr ℂ (fun i => if i.1 = s then x i.2 else 0), by
    intro t ht i
    simp only [Basis.constr_basis, ite_eq_right ht]⟩
  left_inv := by
    intro α
    apply Subtype.ext
    apply e.ext
    rintro ⟨t,i⟩
    simp only [Basis.constr_basis]
    by_cases ht : t = s
    · subst t
      simp
    · simp [ht, α.property t ht i]
  right_inv := by intro x; funext i; simp only [Basis.constr_basis, ite_true]

omit [Fintype ι] in
theorem dualPlane_finrank (s : ι) : finrank ℂ (dualPlane e s) = 3 := by
  rw [(dualPlaneEquiv e s).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem basis_mem_dualPlane (s : ι) (i : Fin 3) : e.dualBasis (s,i) ∈ dualPlane e s := by
  intro t ht j
  simp [ht]

theorem dualPlane_injective : Function.Injective (dualPlane e) := by
  intro s t h
  by_contra hn
  have hm : e.dualBasis (s,0) ∈ dualPlane e t := h ▸ basis_mem_dualPlane e s 0
  have hv := hm s hn 0
  simp at hv

omit [DecidableEq ι] in
theorem contraction_plane (s : ι) (α : Dual ℂ W) (h : α ∈ dualPlane e s)
    (a b : Dual ℂ W) :
    contraction (weighted e w) a b α = w s * det3 e s α a b := by
  classical
  rw [contraction_weighted, Finset.sum_eq_single s]
  · intro t _ ht
    unfold det3
    rw [Matrix.det_fin_three]
    simp [h t ht]
  · simp

omit [DecidableEq ι] [Fintype ι] in
theorem plucker_three (s : ι) (α a b c d : Dual ℂ W) :
    det3 e s α a b * det3 e s α c d - det3 e s α a c * det3 e s α b d +
      det3 e s α a d * det3 e s α b c = 0 := by
  simp [det3, Matrix.det_fin_three]
  ring

omit [DecidableEq ι] in
theorem vanishes_of_mem_plane (s : ι) (α : Dual ℂ W) (h : α ∈ dualPlane e s) :
    vanishes (weighted e w) α := by
  intro a b c d
  simp only [square, contraction_plane e w s α h]
  calc
    _ = 2 * (w s)^2 * (det3 e s α a b * det3 e s α c d -
      det3 e s α a c * det3 e s α b d + det3 e s α a d * det3 e s α b c) := by ring
    _ = 0 := by rw [plucker_three, mul_zero]

omit [Fintype ι] in
theorem eval_axis (s : ι) (p : Coord ι) (x : ι × Fin 3 → ℂ) :
    eval x (axis s p) = eval (fun i => if i.1 = s then x i else 0) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => by_cases hi : i.1 = s <;> simp [hp,hi]

theorem wedge_le_plane (s : ι) :
    wedgeIdeal e (weighted e w) ≤ planeIdeal s := by
  rw [planeIdeal_eq_ker]
  intro p hp
  rw [RingHom.mem_ker]
  apply MvPolynomial.funext
  intro x
  rw [eval_axis, map_zero]
  let α : Dual ℂ W := e.constr ℂ (fun i => if i.1 = s then x i else 0)
  have hα : α ∈ dualPlane e s := by
    intro t ht i
    simp only [α, Basis.constr_basis, ite_eq_right ht]
  have hv := (eval_zero_iff e _ α).mpr (vanishes_of_mem_plane e w s α hα) hp
  rw [RingHom.mem_ker] at hv
  simpa only [α, Basis.constr_basis] using hv

theorem wedge_eq_mixed [Nonempty ι] (hw : ∀ s, w s ≠ 0) :
    wedgeIdeal e (weighted e w) = mixedIdeal ι := by
  apply le_antisymm _ (mixed_le_wedge e w hw)
  rw [mixed_eq_iInf]
  exact le_iInf (wedge_le_plane e w)


omit [DecidableEq ι] [Fintype ι] in
/-- Any prime over the mixed products contains the defining equations of at
least one plane. If a coordinate survives, its block determines that plane. -/
theorem plane_le_prime [Nonempty ι] {J : Ideal (Coord ι)} (hp : J.IsPrime)
    (hm : mixedIdeal ι ≤ J) : ∃ s, planeIdeal s ≤ J := by
  by_cases h : ∀ i, X i ∈ J
  · obtain ⟨s⟩ := ‹Nonempty ι›
    refine ⟨s, Ideal.span_le.mpr ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact h i
  · obtain ⟨i, hi⟩ := not_forall.mp h
    refine ⟨i.1, Ideal.span_le.mpr ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact (hp.mem_or_mem (hm (Ideal.subset_span ⟨j, i, hj, rfl⟩ :
      X j * X i ∈ mixedIdeal ι))).resolve_right hi

omit [Fintype ι] in
theorem minimal_mixed [Nonempty ι] :
    (mixedIdeal ι).minimalPrimes = Set.range planeIdeal := by
  ext J
  constructor
  · intro h
    obtain ⟨s, hs⟩ := plane_le_prime h.1.1 h.1.2
    exact ⟨s, le_antisymm hs (h.2 ⟨planeIdeal_prime _, mixed_le_plane _⟩ hs)⟩
  · rintro ⟨s,rfl⟩
    refine ⟨⟨planeIdeal_prime _, mixed_le_plane _⟩, ?_⟩
    intro J h hle
    obtain ⟨t, ht⟩ := plane_le_prime h.1 h.2
    have he : t = s := by
      by_contra hn
      exact planeIdeal_incomparable hn (ht.trans hle)
    exact he ▸ ht

omit [Fintype ι] [DecidableEq ι] in
theorem plane_zero_iff (s : ι) (α : Dual ℂ W) :
    planeIdeal s ≤ RingHom.ker (eval (fun i => α (e i))) ↔ α ∈ dualPlane e s := by
  constructor
  · intro h t ht i
    have hv := h (show X (t,i) ∈ planeIdeal s from Ideal.subset_span ⟨(t,i), ht, rfl⟩)
    rwa [RingHom.mem_ker, eval_X] at hv
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨t,i⟩, ht, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_X]
    exact h t ht i

theorem vanishes_iff [Nonempty ι] (hw : ∀ s, w s ≠ 0) (α : Dual ℂ W) :
    vanishes (weighted e w) α ↔ ∃ s, α ∈ dualPlane e s := by
  constructor
  · intro h
    have he := (eval_zero_iff e _ α).mpr h
    obtain ⟨s, hs⟩ := plane_le_prime (RingHom.ker_isPrime _)
      ((mixed_le_wedge e w hw).trans he)
    exact ⟨s, (plane_zero_iff e s α).mp hs⟩
  · rintro ⟨s, hs⟩
    exact vanishes_of_mem_plane e w s α hs

/-- In dimension zero the affine scheme is a single reduced point. -/
theorem wedge_empty [IsEmpty ι] : wedgeIdeal e P = ⊥ := by
  rw [eq_bot_iff]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,b,c,d,rfl⟩
  simp [square, lin]

end NcCubic.Paper.Blocks
