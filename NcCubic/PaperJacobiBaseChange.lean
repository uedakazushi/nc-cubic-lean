/- Relative polynomial Jacobi equations, including nonreduced base change.
This file addresses the equations on a chart of the relative parameter
space. It does not assume base change for any sheaf of global sections. -/
module
public import NcCubic.PaperJacobiPolynomial
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiEquations
open MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

abbrev Triple (N : ℕ) := Fin N × Fin N × Fin N
abbrev Index (N : ℕ) := Triple N × (Fin N →₀ ℕ)
abbrev Array3 (N : ℕ) (A : Type*) := Fin N → Fin N → Fin N → A

/-- The contraction in coordinates. Alternation and smoothness are
unnecessary for the identities with change of base. -/
def contraction (F : MvPolynomial (Fin N) A) (P : Array3 N A) (i j : Fin N) :=
  ∑ a, C (P i j a) * pderiv a F

def cyclic (q r : Fin N → Fin N → MvPolynomial (Fin N) A) (i j k : Fin N) :=
  ∑ a, (q i a * pderiv a (r j k) + q j a * pderiv a (r k i) +
    q k a * pderiv a (r i j))

/-- The actual self-bracket, retaining the factor of two even before
restricting to characteristic zero. -/
def self (F : MvPolynomial (Fin N) A) (P : Array3 N A) (t : Triple N) :=
  let q := contraction F P
  let c := cyclic q q t.1 t.2.1 t.2.2
  c + c

def equation (F : MvPolynomial (Fin N) A) (P : Array3 N A) (t : Index N) :=
  (self F P t.1).coeff t.2

def equationsIdeal (F : MvPolynomial (Fin N) A) (P : Array3 N A) : Ideal A :=
  Ideal.span (Set.range (equation F P))

theorem complex_self (F : CubicPolynomial N) (P : Trivector N) (i j k : Fin N) :
    self F (trivectorCoefficient P) (i,j,k) =
      Schouten.coefficients (contractionCoefficients F P) (contractionCoefficients F P) i j k :=
  rfl

variable (F : MvPolynomial (Fin N) A) (P : Array3 N A)

def specialize (f : A →+* B) (P : Array3 N A) : Array3 N B :=
  fun i j k => f (P i j k)

theorem contraction_map (f : A →+* B) (i j : Fin N) :
    contraction (map f F) (specialize f P) i j = map f (contraction F P i j) := by
  simp only [contraction, specialize, map_sum, map_mul, map_C, pderiv_map]

theorem self_map (f : A →+* B) (t : Triple N) :
    self (map f F) (specialize f P) t = map f (self F P t) := by
  simp only [self, cyclic, contraction_map, pderiv_map, map_add, map_sum, map_mul]

theorem equation_map (f : A →+* B) (t : Index N) :
    equation (map f F) (specialize f P) t = f (equation F P t) := by
  rw [equation, self_map, coeff_map, equation]

/-- Equality of defining ideals after arbitrary change of scalars. -/
theorem equationsIdeal_map (f : A →+* B) :
    equationsIdeal (map f F) (specialize f P) = Ideal.map f (equationsIdeal F P) := by
  unfold equationsIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun g : Index N → B => Ideal.span (Set.range g)) (funext (equation_map F P f))

/-- The functor of points over arbitrary commutative rings, including
rings with nilpotents. There is no passage to radicals. -/
theorem le_ker_iff (f : A →+* B) :
    equationsIdeal F P ≤ RingHom.ker f ↔
      ∀ t, self (map f F) (specialize f P) t = 0 := by
  rw [equationsIdeal, Ideal.span_le]
  constructor
  · intro h t
    apply MvPolynomial.ext
    intro d
    change equation (map f F) (specialize f P) (t,d) = 0
    rw [equation_map]
    exact RingHom.mem_ker.mp (h (Set.mem_range_self _))
  · rintro h _ ⟨⟨t,d⟩,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← equation_map, equation]
    exact (congrArg (fun p : MvPolynomial (Fin N) B => p.coeff d) (h t)).trans rfl

theorem equation_range_finite : (Set.range (equation F P)).Finite := by
  have h : (⋃ t : Triple N, (self F P t).coeff '' ↑(self F P t).support).Finite :=
    Set.finite_iUnion fun t => ((self F P t).support.finite_toSet.image _)
  apply (h.insert 0).subset
  rintro _ ⟨⟨t,d⟩,rfl⟩
  change (self F P t).coeff d ∈ _
  by_cases hz : (self F P t).coeff d = 0
  · exact Or.inl hz
  · exact Or.inr (Set.mem_iUnion.mpr ⟨t,d,mem_support_iff.mpr hz,rfl⟩)

theorem equationsIdeal_fg : (equationsIdeal F P).FG :=
  Submodule.fg_span (equation_range_finite F P)

/-- Transition between local generators F and uF of the tautological line. -/
theorem contraction_rescale (u : Aˣ) :
    contraction (C (u : A) * F) (fun i j k => (↑u⁻¹ : A) * P i j k) = contraction F P := by
  funext i j
  apply Finset.sum_congr rfl
  intro a _
  rw [pderiv_C_mul, map_mul, mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem equationsIdeal_rescale (u : Aˣ) :
    equationsIdeal (C (u : A) * F) (fun i j k => (↑u⁻¹ : A) * P i j k) = equationsIdeal F P := by
  have he : equation (C (u : A) * F) (fun i j k => (↑u⁻¹ : A) * P i j k) = equation F P := by
    funext t
    simp only [equation, self, contraction_rescale]
  rw [equationsIdeal, he, equationsIdeal]

section Parameters
variable {J : Type*}

/-- On a chart with linear parameters for P, this tests degree only in
the parameters, independently of the polynomial coordinates on V. -/
def parameterDegree (p : MvPolynomial (Fin N) (MvPolynomial J A)) (d : ℕ) : Prop :=
  ∀ m, (p.coeff m).IsHomogeneous d

private theorem degree_contraction (T : Array3 N (MvPolynomial J A))
    (hT : ∀ i j k, (T i j k).IsHomogeneous 1) (i j : Fin N) :
    parameterDegree (contraction (map C F) T i j) 1 := by
  intro m
  rw [contraction, coeff_sum]
  apply IsHomogeneous.sum
  intro a _
  rw [coeff_C_mul, pderiv_map, coeff_map, mul_comm]
  exact (hT i j a).C_mul _

private theorem degree_pderiv (p : MvPolynomial (Fin N) (MvPolynomial J A))
    (hp : parameterDegree p 1) (i : Fin N) : parameterDegree (pderiv i p) 1 := by
  intro m
  rw [coeff_pderiv, mul_comm]
  simpa only [map_add, map_natCast, map_one] using (hp (m + Finsupp.single i 1)).C_mul
    ((m i : A) + 1)

private theorem degree_product {p q : MvPolynomial (Fin N) (MvPolynomial J A)}
    (hp : parameterDegree p 1) (hq : parameterDegree q 1) (i : Fin N) :
    parameterDegree (p * pderiv i q) 2 := by
  intro m
  rw [coeff_mul]
  apply IsHomogeneous.sum
  intro u _
  exact (hp u.1).mul (degree_pderiv q hq i u.2)

theorem equation_quadratic (T : Array3 N (MvPolynomial J A))
    (hT : ∀ i j k, (T i j k).IsHomogeneous 1) (t : Index N) :
    (equation (map C F) T t).IsHomogeneous 2 := by
  have hd := degree_contraction F T hT
  have hc (i j k : Fin N) :
      parameterDegree (cyclic (contraction (map C F) T) (contraction (map C F) T) i j k) 2 := by
    intro m
    rw [cyclic, coeff_sum]
    apply IsHomogeneous.sum
    intro a _
    simp only [AddMonoidAlgebra.coeff_add]
    exact ((degree_product (hd i a) (hd j k) a m).add
      (degree_product (hd j a) (hd k i) a m)).add (degree_product (hd k a) (hd i j) a m)
  simp only [equation, self, AddMonoidAlgebra.coeff_add]
  exact (hc _ _ _ _).add (hc _ _ _ _)

theorem finite_quadrics (T : Array3 N (MvPolynomial J A))
    (hT : ∀ i j k, (T i j k).IsHomogeneous 1) :
    ∃ s : Set (MvPolynomial J A), s.Finite ∧ (∀ g ∈ s, g.IsHomogeneous 2) ∧
      equationsIdeal (map C F) T = Ideal.span s := by
  refine ⟨_,equation_range_finite (map C F) T,?_,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact equation_quadratic F T hT t

end Parameters
end NcCubic.Paper.JacobiEquations
