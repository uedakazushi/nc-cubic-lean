/- Recover the sparse integer entries from the actual cubic, exterior
volume tensors, and the Jacobi Hessian expression. -/
module

public import NcCubic.PaperMinorData
public import NcCubic.ExteriorComparison
public import NcCubic.CubicDifferential
public import NcCubic.JacobiCriterion
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NcCubic.Paper.Nonelliptic
open Kind MvPolynomial JacobiCriterion Module

theorem eval_pderiv_coord (ℓ r i : Index) :
    eval (Pi.single ℓ 1) (pderiv r (X i : CubicPolynomial 7)) = (delta r i : ℂ) := by
  by_cases h : r = i
  · subst r
    simp [delta]
  · simp [delta, h, Ne.symm h]

theorem eval_coord (ℓ i : Index) :
    eval (Pi.single ℓ 1) (X i : CubicPolynomial 7) = (delta ℓ i : ℂ) := by
  by_cases h : ℓ = i
  · subst i
    simp [delta]
  · simp [delta, h, Ne.symm h]

/-- The integer tensor `third` is the Hessian at the ℓ-th coordinate vector. -/
theorem cast_third (ε : Kind) (b r ℓ : Index) :
    (third ε b r ℓ : ℂ) =
      eval (Pi.single ℓ 1) (pderiv r (pderiv b (cubic ε))) := by
  rw [pderiv_cubic]
  have h₂ : pderiv r (2 : CubicPolynomial 7) = 0 := by
    simpa using (pderiv r : Derivation ℂ (CubicPolynomial 7) (CubicPolynomial 7)).map_natCast 2
  have h₃ : pderiv r (3 : CubicPolynomial 7) = 0 := by
    simpa using (pderiv r : Derivation ℂ (CubicPolynomial 7) (CubicPolynomial 7)).map_natCast 3
  cases ε <;> fin_cases b <;>
    simp [third, quad, partials, h₂, h₃,
      -pderiv_X, -eval_X, eval_pderiv_coord, eval_coord] <;> ring

/-- Equivalently, it is the constant third partial itself. -/
theorem third_polynomial (ε : Kind) (b r ℓ : Index) :
    pderiv ℓ (pderiv r (pderiv b (cubic ε))) = C (third ε b r ℓ : ℂ) := by
  apply MvPolynomial.funext
  intro v
  have he := CubicDifferential.eval_linear
    (CubicDifferential.second_derivative_homogeneous (cubic_homogeneous ε) r b)
    (Pi.single ℓ 1) v
  rw [eval_C, cast_third, he]
  simp [Pi.single_apply]

def frame (t : Triple) : Fin 3 → CoordinateSpace 7 :=
  ![Pi.single t.1 1, Pi.single t.2.1 1, Pi.single t.2.2 1]

def volume (c : Col) : Trivector 7 :=
  exteriorTrivectorEquiv 7 (exteriorPower.ιMulti ℂ 3 (frame (triple c)))

def P₀ : Trivector 7 := volume 0 + volume 31

def value (p : Index × ℤ) (k : Index) : ℂ :=
  if k = p.1 then (p.2 : ℂ) else 0

theorem volume_coeff (c : Col) (i j k : Index) :
    trivectorCoefficient (volume c) i j k = value (complete (triple c) i j) k := by
  unfold volume trivectorCoefficient
  rw [exteriorTrivectorEquiv_volume]
  change (Matrix.of (fun r a : Fin 3 =>
    (![coordinateCovector i, coordinateCovector j, coordinateCovector k] r)
      (frame (triple c) a))).det = _
  rw [Matrix.det_fin_three]
  have h := triple_sorted c
  generalize triple c = t at h ⊢
  rcases t with ⟨x,y,z⟩
  change x < y ∧ y < z at h
  have hxy := h.1.ne
  have hyz := h.2.ne
  have hxz := (lt_trans h.1 h.2).ne
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hzx := hxz.symm
  have cases3 (v : Index) : v = x ∨ v = y ∨ v = z ∨ (v ≠ x ∧ v ≠ y ∧ v ≠ z) := by
    by_cases h₁ : v = x
    · exact Or.inl h₁
    by_cases h₂ : v = y
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : v = z
    · exact Or.inr (Or.inr (Or.inl h₃))
    exact Or.inr (Or.inr (Or.inr ⟨h₁,h₂,h₃⟩))
  rcases cases3 i with rfl | rfl | rfl | ⟨hix,hiy,hiz⟩ <;>
    rcases cases3 j with rfl | rfl | rfl | ⟨hjx,hjy,hjz⟩ <;>
    simp_all [frame, coordinateCovector, Pi.single_apply, value, complete, neg_ite]

theorem base_coeff (i j k : Index) :
    trivectorCoefficient P₀ i j k = value (base i j) k := by
  have he : trivectorCoefficient P₀ i j k =
      trivectorCoefficient (volume 0) i j k + trivectorCoefficient (volume 31) i j k := rfl
  rw [he, volume_coeff, volume_coeff, show triple 0 = (0,1,2) from rfl,
    show triple 31 = (3,4,5) from rfl]
  unfold base
  fin_cases i <;> simp [complete, value]

theorem cast_term (ε : Kind) (ℓ : Index) (x y : Index × ℤ) :
    (term ε ℓ x y : ℂ) = ∑ r, ∑ b,
      -value x r * value y b * (third ε b r ℓ : ℂ) := by
  rw [Finset.sum_eq_single x.1]
  · rw [Finset.sum_eq_single y.1]
    · by_cases hx : x.2 = 0
      · simp [term, hx, value]
      by_cases hy : y.2 = 0
      · simp [term, hy, value]
      simp [term, value, hx, hy]
    · intro i _ hi
      simp [value, hi]
    · simp
  · intro i _ hi
    simp [value, hi]
  · simp

theorem cast_cyclic (ε : Kind) (c : Col) (i j k a ℓ : Index) :
    (cyclic ε (triple c) i j k a ℓ : ℂ) =
      ∑ r, ∑ b, (trivectorCoefficient (volume c) i r a * trivectorCoefficient P₀ j k b +
        trivectorCoefficient P₀ i r a * trivectorCoefficient (volume c) j k b) *
          (third ε b r ℓ : ℂ) := by
  rw [cyclic, Int.cast_add, cast_term, cast_term]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  rw [coefficient_swap_middle (volume c) i r a, coefficient_swap_middle P₀ i r a,
    volume_coeff, volume_coeff, base_coeff, base_coeff, add_mul]

end NcCubic.Paper.Nonelliptic
