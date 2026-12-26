/- The two smooth cubic fivefolds in A-v66, equation (ne:F). -/
module

public import NcCubic.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace NcCubic.Paper
open MvPolynomial

namespace Nonelliptic

inductive Kind
  | node
  | cusp
  deriving DecidableEq

open Kind

abbrev coord (i : Fin 7) : CubicPolynomial 7 := X i

/-- Coordinates 0 through 6 are x,y,z,a,b,c,u in this order. -/
def cubic (ε : Kind) : CubicPolynomial 7 :=
  (match ε with
   | node => coord 0 * coord 1 * coord 2 + coord 1 ^ 3 + coord 2 ^ 3
   | cusp => coord 0 * coord 2 ^ 2 + coord 1 ^ 3) +
  coord 3 ^ 3 + coord 4 ^ 3 + coord 5 ^ 3 +
  coord 6 * (coord 0 ^ 2 + coord 3 ^ 2 + coord 4 ^ 2 + coord 5 ^ 2) + coord 6 ^ 3

theorem cubic_ne (ε : Kind) : cubic ε ≠ 0 := by
  intro h
  have he := congrArg (eval (fun _ => (1 : ℂ))) h
  cases ε <;> norm_num [cubic, coord] at he

theorem cubic_homogeneous (ε : Kind) : (cubic ε).IsHomogeneous 3 := by
  have hx (i : Fin 7) := isHomogeneous_X ℂ i
  have hp (i : Fin 7) (m : ℕ) := isHomogeneous_X_pow (R := ℂ) i m
  have h := (hx 6).mul ((((hp 0 2).add (hp 3 2)).add (hp 4 2)).add (hp 5 2))
  unfold cubic coord
  refine ((((IsHomogeneous.add ?_ (hp 3 3)).add (hp 4 3)).add (hp 5 3)).add h).add (hp 6 3)
  cases ε with
  | node => exact ((((hx 0).mul (hx 1)).mul (hx 2)).add (hp 1 3)).add (hp 2 3)
  | cusp => exact ((hx 0).mul (hp 2 2)).add (hp 1 3)

/-- The gradient formula, both for the polynomial ring and upon evaluation. -/
def partials {R : Type*} [CommRing R] (ε : Kind) (v : Fin 7 → R) : Fin 7 → R :=
  ![(match ε with | node => v 1 * v 2 | cusp => v 2 ^ 2) + 2 * v 6 * v 0,
    (match ε with | node => v 0 * v 2 + 3 * v 1 ^ 2 | cusp => 3 * v 1 ^ 2),
    (match ε with | node => v 0 * v 1 + 3 * v 2 ^ 2 | cusp => 2 * v 0 * v 2),
    3 * v 3 ^ 2 + 2 * v 6 * v 3,
    3 * v 4 ^ 2 + 2 * v 6 * v 4,
    3 * v 5 ^ 2 + 2 * v 6 * v 5,
    v 0 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + 3 * v 6 ^ 2]

theorem pderiv_cubic (ε : Kind) (i : Fin 7) :
    pderiv i (cubic ε) = partials ε (X (R := ℂ)) i := by
  cases ε <;> fin_cases i <;>
    norm_num [cubic, coord, partials, pderiv_pow, pderiv_mul, Pi.single_apply] <;> ring

theorem eval_pderiv_cubic (ε : Kind) (v : CoordinateSpace 7) (i : Fin 7) :
    eval v (pderiv i (cubic ε)) = partials ε v i := by
  rw [pderiv_cubic]
  cases ε <;> fin_cases i <;> simp [partials]

theorem square_witness {a u : ℂ} (h : 3 * a ^ 2 + 2 * u * a = 0) :
    ∃ r : ℕ, 9 * a ^ 2 = (r : ℂ) * u ^ 2 := by
  have ha : a * (3 * a + 2 * u) = 0 := by linear_combination h
  rcases mul_eq_zero.mp ha with h₁ | h₁
  · exact ⟨0, by simp [h₁]⟩
  · refine ⟨4, ?_⟩
    push_cast
    linear_combination (3 * a - 2 * u) * h₁

theorem node_witness {x y z u : ℂ} (hu : u ≠ 0)
    (hx : y * z + 2 * u * x = 0) (hy : x * z + 3 * y ^ 2 = 0)
    (hz : x * y + 3 * z ^ 2 = 0) : ∃ r : ℕ, 9 * x ^ 2 = (r : ℂ) * u ^ 2 := by
  have h : y * z * (x ^ 2 - 9 * y * z) = 0 := by
    linear_combination x * y * hy - 3 * y ^ 2 * hz
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  have hyz : y * z ≠ 0 := by
    intro h'
    rw [h', zero_add] at hx
    exact mul_ne_zero (mul_ne_zero two_ne_zero hu) hx0 hx
  have he := (mul_eq_zero.mp h).resolve_left hyz
  have hp : x * (x + 18 * u) = 0 := by linear_combination he + 9 * hx
  have hs := (mul_eq_zero.mp hp).resolve_left hx0
  refine ⟨2916, ?_⟩
  push_cast
  linear_combination 9 * (x - 18 * u) * hs

theorem cusp_witness {x z u : ℂ} (hu : u ≠ 0)
    (hx : z ^ 2 + 2 * u * x = 0) (hz : 2 * x * z = 0) :
    ∃ r : ℕ, 9 * x ^ 2 = (r : ℂ) * u ^ 2 := by
  have he : u * x ^ 2 = 0 := by linear_combination x / 2 * hx - z / 4 * hz
  exact ⟨0, by simp [(mul_eq_zero.mp he).resolve_left hu]⟩

/-- No normalization of u is necessary. The equation for u gives a
strictly positive integer times u² equal to zero. -/
theorem center_zero {x a b c u : ℂ}
    (hx : u ≠ 0 → ∃ r : ℕ, 9 * x ^ 2 = (r : ℂ) * u ^ 2)
    (ha : 3 * a ^ 2 + 2 * u * a = 0) (hb : 3 * b ^ 2 + 2 * u * b = 0)
    (hc : 3 * c ^ 2 + 2 * u * c = 0)
    (hu : x ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + 3 * u ^ 2 = 0) : u = 0 := by
  by_contra hn
  obtain ⟨r, hr⟩ := hx hn
  obtain ⟨ra, hra⟩ := square_witness ha
  obtain ⟨rb, hrb⟩ := square_witness hb
  obtain ⟨rc, hrc⟩ := square_witness hc
  have he : ((r + ra + rb + rc + 27 : ℕ) : ℂ) * u ^ 2 = 0 := by
    push_cast
    linear_combination 9 * hu - hr - hra - hrb - hrc
  have hp : ((r + ra + rb + rc + 27 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero hp (pow_ne_zero _ hn) he

theorem isolated (ε : Kind) : HasIsolatedGradientZero (cubic ε) := by
  intro v hv
  simp only [eval_pderiv_cubic] at hv
  have ha : 3 * v 3 ^ 2 + 2 * v 6 * v 3 = 0 := hv 3
  have hb : 3 * v 4 ^ 2 + 2 * v 6 * v 4 = 0 := hv 4
  have hc : 3 * v 5 ^ 2 + 2 * v 6 * v 5 = 0 := hv 5
  have hu : v 0 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + 3 * v 6 ^ 2 = 0 := hv 6
  have h0 : v 6 = 0 := by
    apply center_zero _ ha hb hc hu
    intro hn
    cases ε with
    | node => exact node_witness (y := v 1) (z := v 2) hn (hv 0) (hv 1) (hv 2)
    | cusp => exact cusp_witness (z := v 2) hn (hv 0) (hv 2)
  norm_num [h0] at ha hb hc
  norm_num [h0, ha, hb, hc] at hu
  have hy := hv 1
  have hz := hv 2
  have hx := hv 0
  cases ε with
  | node =>
    norm_num [partials, hu] at hy hz
    funext i
    fin_cases i <;> simp [h0, ha, hb, hc, hu, hy, hz]
  | cusp =>
    norm_num [partials, hu] at hx hy
    funext i
    fin_cases i <;> simp [h0, ha, hb, hc, hu, hy, hx]

theorem gradient_iff (ε : Kind) (v : CoordinateSpace 7) :
    (∀ i, eval v (pderiv i (cubic ε)) = 0) ↔ v = 0 := by
  refine ⟨isolated ε v, ?_⟩
  rintro rfl i
  rw [eval_pderiv_cubic]
  cases ε <;> fin_cases i <;> simp [partials]

end Nonelliptic

/-- A-v66, Lemma `ne:smooth`, including the assertion at the origin. -/
def SmoothStatement : Prop :=
  ∀ ε : Nonelliptic.Kind, Nonelliptic.cubic ε ≠ 0 ∧
    (Nonelliptic.cubic ε).IsHomogeneous 3 ∧
    ∀ v : CoordinateSpace 7, (∀ i, eval v (pderiv i (Nonelliptic.cubic ε)) = 0) ↔ v = 0

theorem smooth : SmoothStatement := fun ε =>
  ⟨Nonelliptic.cubic_ne ε, Nonelliptic.cubic_homogeneous ε, Nonelliptic.gradient_iff ε⟩

end NcCubic.Paper
