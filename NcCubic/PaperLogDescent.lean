/- Descent to projective tangent spaces. Polynomiality on affine slices
and the transition rule on overlaps give the regular twisted form. -/
module
public import NcCubic.PaperLogForms
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {I : Type} {k m : ℕ}

theorem homogeneous_eval {σ : Type} {p : MvPolynomial σ ℂ} {d : ℕ}
    (h : p.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) p = c ^ d * eval x p := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq => rw [map_add, ip, iq, map_add, mul_add]
  | monomial s r hr =>
    have hd : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hr
    simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
    ring

theorem differential_smul {p : Poly k m} {d : ℕ} (h : p.IsHomogeneous d) (c : ℂ)
    (x v : Space k m) :
    differential p (c • x) (c • v) = c ^ d * differential p x v := by
  have he : line p (c • x) (c • v) = fun t => c ^ d * line p x v t := by
    funext t
    rw [line, line, smul_comm t c, ← smul_add, homogeneous_eval h]
  apply (hasDerivAt_line p (c • x) (c • v)).unique
  rw [he]
  exact (hasDerivAt_line p x v).const_mul _

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]

theorem insertFirst_congr (A : V [⋀^(Unit ⊕ I)]→ₗ[ℂ] ℂ) (x : V) (v w : I → V)
    (h : ∀ i, v i - w i ∈ ℂ ∙ x) : insertFirst A x v = insertFirst A x w := by
  classical
  suffices hh : ∀ s : Finset I, insertFirst A x (s.piecewise v w) = insertFirst A x w by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h i)
    have hw : v i = (s.piecewise v w) i + a • x := by
      simp [hi,ha]
    rw [Finset.piecewise_insert, hw, AlternatingMap.map_update_add, Function.update_eq_self,
      AlternatingMap.map_update_smul, insertFirst_horizontal A x (Function.update (s.piecewise v w) i x) i
        (by simp), smul_zero,
      add_zero, ih]

/-- Descent is independent of all representatives, even when there are
no arguments (the contracted map is a scalar). -/
theorem existsUnique_quotient (A : V [⋀^(Unit ⊕ I)]→ₗ[ℂ] ℂ) (x : V) :
    ∃! B : (V ⧸ ℂ ∙ x) [⋀^I]→ₗ[ℂ] ℂ, B.compLinearMap (ℂ ∙ x).mkQ = insertFirst A x := by
  let W := ℂ ∙ x
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  refine ⟨(insertFirst A x).compLinearMap s, ?_, ?_⟩
  · ext v
    apply insertFirst_congr
    intro i
    exact (Submodule.Quotient.eq W).mp (LinearMap.congr_fun hs (W.mkQ (v i)))
  · intro B hB
    rw [← hB, AlternatingMap.compLinearMap_assoc, hs]
    rfl

end

variable [Fintype I] [DecidableEq I]

def quotientForm (p : Unit ⊕ I → Poly k m) (x : Space k m) :
    (Space k m ⧸ ℂ ∙ x) [⋀^I]→ₗ[ℂ] ℂ :=
  (existsUnique_quotient (dWedge p x) x).choose

theorem quotientForm_apply (p : Unit ⊕ I → Poly k m) (x : Space k m) (v : I → Space k m) :
    quotientForm p x (fun i => (ℂ ∙ x).mkQ (v i)) = contracted p x v := by
  exact DFunLike.congr_fun (existsUnique_quotient (dWedge p x) x).choose_spec.1 v

theorem contracted_smul {p : Unit ⊕ I → Poly k m} {d : Unit ⊕ I → ℕ}
    (h : ∀ i, (p i).IsHomogeneous (d i)) (c : ℂ) (x : Space k m) (v : I → Space k m) :
    contracted p (c • x) (fun i => c • v i) = c ^ (∑ i, d i) * contracted p x v := by
  rw [contracted_apply, contracted_apply, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column]
  congr 1
  ext i j
  cases j <;> simp [differential_smul (h i)]

/-- Polynomial in the basepoint on the entire cone. No poles arise,
including at points where a logarithmic expression is undefined. -/
theorem contracted_regular (p : Unit ⊕ I → Poly k m) (v : I → Space k m) :
    ∃ Q : Poly k m, ∀ x, contracted p x v = eval x Q := by
  let a : Unit ⊕ I → BlockIndex k m → Poly k m :=
    cons (fun i => X i) (fun j i => C (v j i))
  let M : Matrix (Unit ⊕ I) (Unit ⊕ I) (Poly k m) :=
    Matrix.of fun i j => ∑ l, pderiv l (p i) * a j l
  refine ⟨M.det, fun x => ?_⟩
  rw [contracted_apply, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> simp [a,M,differential_apply]

end NcCubic.Paper.Log
