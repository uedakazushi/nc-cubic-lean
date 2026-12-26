/- Division by a smooth hypersurface equation lowers the order along
any centre in it by exactly one. No smoothness of the centre is used. -/
module
public import NcCubic.LiftingDerivation
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
variable {A : Type*} [CommRing A] [Algebra ℂ A] {I : Ideal A} {F : A}

theorem normal_combination [IsDomain A] {ι : Type*} [Fintype ι] (b : Frame A ι)
    (hF : F ≠ 0) [Algebra.FormallySmooth ℂ (A ⧸ Ideal.span {F})] :
    ∃ a : ι → A, b.combination a F - 1 ∈ Ideal.span {F} := by
  obtain ⟨c,hc,he⟩ := b.normal_euler (Ideal.span {F})
  choose a ha using fun i => Ideal.mem_span_singleton.mp (hc i)
  refine ⟨a,Ideal.mem_span_singleton.mpr ?_⟩
  have h := he F (Ideal.mem_span_singleton_self _)
  rw [Ideal.span_singleton_pow] at h
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
  use z
  apply mul_left_cancel₀ hF
  rw [mul_sub, mul_one, ← mul_assoc,← sq,← hz,
    Frame.combination_apply,Frame.combination_apply,Finset.mul_sum]
  simp only [ha,mul_assoc]

theorem normal_deriv [IsDomain A] {ι : Type*} [Fintype ι] (b : Frame A ι)
    (hF : F ≠ 0) [Algebra.FormallySmooth ℂ (A ⧸ Ideal.span {F})] :
    ∃ D : Derivation ℂ A A, D F - 1 ∈ Ideal.span {F} := by
  obtain ⟨a,ha⟩ := normal_combination b hF
  exact ⟨b.combination a,ha⟩

/-- A weighted first-order relation determines an element successively
modulo increasing powers. Differentiating increases the weight by one. -/
theorem weighted (D : Derivation ℂ A A) (hF : F ∈ I) (hd : D F - 1 ∈ I)
    (q : ℕ) {x a : A} {m : ℕ} (hm : 1 ≤ m) (ha : a - m ∈ I)
    (h : a*x + F*D x ∈ I^q) : x ∈ I^q := by
  induction q generalizing m x a with
  | zero => simp
  | succ q ih =>
    have hx := ih hm ha (Ideal.pow_le_pow_right q.le_succ h)
    have hd' : a + D F - ((m+1:ℕ):A) ∈ I := by
      rw [Nat.cast_add,Nat.cast_one,add_sub_add_comm]
      exact I.add_mem ha hd
    have hdx : D x ∈ I^q := by
      apply ih (Nat.succ_pos _) hd'
      have h' := (I^q).sub_mem (deriv_mem D h) (Ideal.mul_mem_right (D a) _ hx)
      rw [map_add,D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h'
      convert h' using 1
      ring
    apply nat_cancel hm
    have hf : F*D x ∈ I^(q+1) := by rw [pow_succ']; exact Ideal.mul_mem_mul hF hdx
    have hax : (a-m)*x ∈ I^(q+1) := by rw [pow_succ']; exact Ideal.mul_mem_mul ha hx
    convert (I^(q+1)).sub_mem ((I^(q+1)).sub_mem h hf) hax using 1
    ring

theorem divide_of_normal (D : Derivation ℂ A A) (hd : D F - 1 ∈ I)
    (hi : F ∈ I) {q : ℕ} {x : A} : F*x ∈ I^(q+1) ↔ x ∈ I^q := by
  constructor
  · intro h
    apply weighted D hi hd q (m := 1) (a := D F) le_rfl (by simpa using hd)
    have h' := deriv_mem D h
    rwa [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm x,add_comm] at h'
  · intro hx
    rw [pow_succ']
    exact Ideal.mul_mem_mul hi hx

theorem divide [IsDomain A] {ι : Type*} [Fintype ι] (b : Frame A ι)
    (hF : F ≠ 0) [Algebra.FormallySmooth ℂ (A ⧸ Ideal.span {F})]
    (hi : F ∈ I) {q : ℕ} {x : A} : F*x ∈ I^(q+1) ↔ x ∈ I^q := by
  obtain ⟨D,hd⟩ := normal_deriv b hF
  exact divide_of_normal D ((Ideal.span_singleton_le_iff_mem I).mpr hi hd) hi

end NcCubic.Paper.Lifting
