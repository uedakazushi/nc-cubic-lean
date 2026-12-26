/- Differential tests for ideal powers in characteristic zero. -/
module
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open scoped Classical
variable {A : Type*} [CommRing A] [Algebra ℂ A] {I : Ideal A} {q : ℕ}

theorem deriv_mem (D : Derivation ℂ A A) {x : A} (hx : x ∈ I^(q+1)) : D x ∈ I^q := by
  induction q generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x => D x ∈ I^(n+1)) hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
      rw [mul_comm,pow_succ]
      exact Ideal.mul_mem_mul (ih ha) hb
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

/-- A derivation congruent to the identity on the conormal module acts
by multiplication by the degree on every associated graded piece. -/
theorem symbol (E : Derivation ℂ A A) (hE : ∀ y ∈ I, E y - y ∈ I^2)
    (hq : 1 ≤ q) {x : A} (hx : x ∈ I^q) : E x - q*x ∈ I^(q+1) := by
  induction q, hq using Nat.le_induction generalizing x with
  | base =>
    simpa using hE x (by simpa using hx)
  | succ q hq ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x => E x - ((q+1:ℕ):A)*x ∈ I^(q+1+1)) hx ?_ ?_
    · intro a ha b hb
      have e : E (a*b) - ((q+1:ℕ):A)*(a*b) =
          a*(E b - b) + (E a - q*a)*b := by
        rw [E.leibniz, smul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [e]
      apply Ideal.add_mem
      · rw [show q+1+1 = q+2 by rfl,pow_add]
        exact Ideal.mul_mem_mul ha (hE b hb)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
    · intro a b ha hb
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem nat_cancel {x : A} (hq : 1 ≤ q) (h : (q:A)*x ∈ I) : x ∈ I := by
  have hu : IsUnit (q:A) := by
    have hz : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ A)
  exact (I.unit_mul_mem_iff_mem hu).mp h

theorem section_square (I : Ideal A) [Algebra.FormallySmooth ℂ (A ⧸ I)] :
    ∃ φ : A ⧸ I →ₐ[ℂ] A ⧸ I^2, ∀ x,
      Ideal.Quotient.factor (I.pow_le_self (by decide : 2 ≠ 0)) (φ x) = x := by
  let h : I^2 ≤ I := I.pow_le_self (by decide)
  let g := Ideal.Quotient.factorₐ ℂ h
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective h
  have hn : IsNilpotent (RingHom.ker g) := by
    change IsNilpotent (RingHom.ker (Ideal.Quotient.factor h))
    rw [Ideal.Quotient.factor_ker]
    exact ⟨2,by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  exact ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℂ _) g hg hn,
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℂ _) g hg hn⟩


/-- Coordinates on an affine space, in the form used on projective charts. -/
structure Frame (A : Type*) [CommRing A] [Algebra ℂ A] (ι : Type*) where
  x : ι → A
  D : ι → Derivation ℂ A A
  gen : Algebra.adjoin ℂ (Set.range x) = ⊤
  dual : ∀ i j, D i (x j) = if i = j then (1:A) else 0

namespace Frame
variable {ι : Type*} [Fintype ι] (b : Frame A ι)

def combination (c : ι → A) : Derivation ℂ A A := ∑ i, c i • b.D i

theorem combination_apply (c : ι → A) (x : A) :
    b.combination c x = ∑ i, c i * b.D i x := by
  change ((∑ i, c i • b.D i : Derivation ℂ A A) : A →ₗ[ℂ] A) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp

theorem combination_x (c : ι → A) (j : ι) : b.combination c (b.x j) = c j := by
  classical
  simp [combination_apply,b.dual]

/-- Smoothness splits the square-zero extension. Apply the difference
between the two lifts of the coordinate functions to build an Euler
derivation in the normal directions. -/
theorem normal_euler (I : Ideal A) [Algebra.FormallySmooth ℂ (A ⧸ I)] :
    ∃ c : ι → A, (∀ i, c i ∈ I) ∧ ∀ y ∈ I, b.combination c y - y ∈ I^2 := by
  classical
  obtain ⟨φ,hφ⟩ := section_square I
  let f := φ.comp (Ideal.Quotient.mkₐ ℂ I)
  let g := Ideal.Quotient.mkₐ ℂ (I^2)
  have hu : ∀ y, ∃ z ∈ I, g z = g y - f y := by
    intro y
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (g y - f y)
    refine ⟨z,?_,hz⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := congrArg (Ideal.Quotient.factor (I.pow_le_self (by decide : 2 ≠ 0))) hz
    rw [map_sub,show f y = φ (Ideal.Quotient.mk I y) from rfl,hφ] at h
    exact h.trans (sub_self _)
  choose u huI hu using hu
  let c := fun i => u (b.x i)
  let E := b.combination c
  refine ⟨c,fun i => huI _,?_⟩
  have hh (x y : A) : (g x - f x) * (g y - f y) = 0 := by
    rw [← hu,← hu,← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [sq]
    exact Ideal.mul_mem_mul (huI x) (huI y)
  have he (y : A) : g (E y) = g y - f y := by
    have hy : y ∈ Algebra.adjoin ℂ (Set.range b.x) := b.gen.symm ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [show E (b.x i) = c i from b.combination_x c i]
      exact hu _
    | algebraMap a =>
      rw [E.map_algebraMap,map_zero,g.commutes,f.commutes,sub_self]
    | add x y _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]; ring
    | mul x y _ _ hx hy =>
      rw [E.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,map_mul,hx,hy]
      linear_combination hh x y
  intro y hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g (E y - y) = 0
  rw [map_sub,he,show f y = φ (Ideal.Quotient.mk I y) from rfl,
    Ideal.Quotient.eq_zero_iff_mem.mpr hy,map_zero,sub_zero,sub_self]

theorem infinitesimal_test [Algebra.FormallySmooth ℂ (A ⧸ I)]
    (hq : 1 ≤ q) {x : A} (hx : x ∈ I^q)
    (hD : ∀ i, b.D i x ∈ I^q) : x ∈ I^(q+1) := by
  obtain ⟨c,hc,he⟩ := b.normal_euler I
  have h := symbol _ he hq hx
  have hm : b.combination c x ∈ I^(q+1) := by
    rw [combination_apply,pow_succ']
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hc i) (hD i)
  exact nat_cancel hq (by simpa using Ideal.sub_mem _ hm h)

end Frame
end NcCubic.Paper.Lifting
