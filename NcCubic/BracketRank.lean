/- Intrinsic evaluation rank via arbitrary finite families of functions. -/
module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.BracketRank
open MvPolynomial Matrix

variable {A : Type} {n m : ℕ} (B : A → A → ℂ)

def matrix (a : Fin n → A) (b : Fin m → A) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun l j => B (a j) (b l)

/-- The rank of the pairing on all functions, defined by a bound on
all finite submatrices and attainment of that bound. -/
def HasRank (r : ℕ) : Prop :=
  (∀ (p q : ℕ) (a : Fin p → A) (b : Fin q → A), (matrix B a b).rank ≤ r) ∧
  ∃ (p : ℕ) (a : Fin p → A), (matrix B a a).rank = r

theorem rank_unique {r s : ℕ} (hr : HasRank B r) (hs : HasRank B s) : r = s := by
  obtain ⟨p,a,ha⟩ := hr.2
  obtain ⟨q,b,hb⟩ := hs.2
  exact le_antisymm (ha ▸ hs.1 p p a a) (hb ▸ hr.1 q q b b)

theorem hasRank_of_generators {x : Fin n → A} {r : ℕ}
    (skew : ∀ a b, B a b = -B b a)
    (span : ∀ b, ∃ v : Fin n → ℂ, ∀ a, B a b = ∑ i, v i * B a (x i))
    (hr : (matrix B x x).rank = r) : HasRank B r := by
  refine ⟨?_, n, x, hr⟩
  intro p q a b
  choose v hv using span
  let L : Matrix (Fin q) (Fin n) ℂ := Matrix.of fun i j => v (b i) j
  let R : Matrix (Fin n) (Fin p) ℂ := Matrix.of fun i j => v (a j) i
  have eL : matrix B a b = L * matrix B a x := Matrix.ext fun i j => hv _ _
  have eR : matrix B a x = matrix B x x * R := by
    ext i j
    change B (a j) (x i) = ∑ k, B (x k) (x i) * v (a j) k
    rw [skew, hv, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [skew (x i), mul_neg, neg_neg, mul_comm]
  rw [eL, eR, ← hr]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

variable [CommRing A]

/-- The Leibniz rule alone makes the chart generators span all columns,
also for quotient rings which may have relations. -/
theorem span_of_polynomial (x : Fin n → A)
    (e : MvPolynomial (Fin m) ℂ →+* A) (he : Function.Surjective e)
    (v : Fin m → Fin n) (hX : ∀ j, e (X j) = x (v j)) (z : A →+* ℂ)
    (hc : ∀ a c, B a (e (C c)) = 0)
    (hadd : ∀ a b c, B a (b + c) = B a b + B a c)
    (hmul : ∀ a b c, B a (b * c) = z b * B a c + z c * B a b)
    (b : A) : ∃ w : Fin n → ℂ, ∀ a, B a b = ∑ i, w i * B a (x i) := by
  obtain ⟨p, rfl⟩ := he b
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun a => by simp [hc]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨w,hw⟩ := hq
    exact ⟨u + w, fun a => by
      simp only [map_add, hadd, hu, hw, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨fun j => (if j = v i then z (e p) else 0) + z (x (v i)) * u j, ?_⟩
    intro a
    rw [map_mul, hmul, hX, hu, Finset.mul_sum]
    simp [add_mul, Finset.sum_add_distrib, ite_mul, mul_assoc]

omit [CommRing A] in
/-- Passing to a surjective image preserves the test rank if the
pairing on the quotient pulls back to the given pairing. -/
theorem HasRank.descend {D : Type} {B : A → A → ℂ} {r : ℕ} (hr : HasRank B r)
    (f : A → D) (hf : Function.Surjective f) (B' : D → D → ℂ)
    (h : ∀ a b, B' (f a) (f b) = B a b) : HasRank B' r := by
  have e (p q : ℕ) (a : Fin p → A) (b : Fin q → A) :
      matrix B' (f ∘ a) (f ∘ b) = matrix B a b := Matrix.ext fun i j => h (a j) (b i)
  constructor
  · intro p q a b
    choose a' ha using fun j => hf (a j)
    choose b' hb using fun i => hf (b i)
    rw [← show f ∘ a' = a from funext ha, ← show f ∘ b' = b from funext hb, e]
    exact hr.1 _ _ a' b'
  · obtain ⟨p,a,ha⟩ := hr.2
    exact ⟨p, f ∘ a, (congrArg Matrix.rank (e _ _ a a)).trans ha⟩

end NcCubic.BracketRank
