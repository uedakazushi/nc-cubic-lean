/- Factor a rank-one matrix over a factorial ring, then remove the two
regular multipliers from a factorization on the cone. -/
module
public import NcCubic.PolarDepthInterface
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N : ℕ} {ι : Type} [Fintype ι]

theorem RankOne.factor {T : Type} [CommRing T] [IsDomain T] [IsGCDMonoid T]
    {B : ι → ι → T} (h : RankOne B) : ∃ u v : ι → T, ∀ i j, B i j = u i * v j := by
  by_cases hz : ∀ i j, B i j = 0
  · exact ⟨0,0,fun i j => by simp [hz]⟩
  push Not at hz
  obtain ⟨i₀,j₀,h₀⟩ := hz
  let : NormalizedGCDMonoid T := Classical.choice inferInstance
  let w : ι → T := fun i => B i j₀
  let g := Finset.univ.gcd w
  have hd (i : ι) : g ∣ B i j₀ := Finset.gcd_dvd (f := w) (Finset.mem_univ i)
  choose u hu using hd
  have hv (j : ι) : B i₀ j₀ ∣ g * B i₀ j := by
    apply dvd_trans _ (Finset.gcd_mul_right' Finset.univ w (B i₀ j)).dvd
    apply Finset.dvd_gcd
    intro i _
    change B i₀ j₀ ∣ B i j₀ * B i₀ j
    rw [h i j₀ i₀ j]
    exact dvd_mul_left _ _
  choose v hv using hv
  refine ⟨u,v,fun i j => mul_right_cancel₀ h₀ ?_⟩
  calc
    B i j * B i₀ j₀ = B i j₀ * B i₀ j := h i j i₀ j₀
    _ = u i * (g * B i₀ j) := by rw [hu i]; ring
    _ = u i * v j * B i₀ j₀ := by rw [hv j]; ring

omit [Fintype ι] in
theorem RegularPair.divide {T : Type} [CommRing T] [IsDomain T]
    {p q : T} (h : RegularPair p q) {x y x' y' : ι → T} {A : ι → ι → T}
    (h₀ : ∀ i j, x i * y j = p * p * A i j)
    (h₁ : ∀ i j, x' i * y j = q * p * A i j)
    (h₂ : ∀ i j, x i * y' j = p * q * A i j) :
    ∃ u v : ι → T, ∀ i j, A i j = u i * v j := by
  by_cases hz : ∀ i j, A i j = 0
  · exact ⟨0,0,fun i j => by simp [hz]⟩
  push Not at hz
  obtain ⟨a,b,hab⟩ := hz
  have hn : x a * y b ≠ 0 := by
    rw [h₀]
    exact mul_ne_zero (mul_ne_zero h.1 h.1) hab
  have hx (i : ι) : ∃ c, p*c = x i := by
    apply h.2.2 (x i) (x' i)
    apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
    rw [mul_assoc, mul_assoc, h₀, h₁]
    ring
  have hy (j : ι) : ∃ c, p*c = y j := by
    apply h.2.2 (y j) (y' j)
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [mul_left_comm, mul_left_comm (x a) p, h₀, h₂]
    ring
  choose u hu using hx
  choose v hv using hy
  refine ⟨u,v,fun i j => mul_left_cancel₀ (mul_ne_zero h.1 h.1) ?_⟩
  rw [← h₀, ← hu, ← hv]
  ring

theorem remove (F : Equation N ℂ) (hN : 5 ≤ N)
    (p : Bool → S N) (A : ι → ι → S N) (B : Bool × ι → Bool × ι → S N)
    (hp : RegularPair (Q F (p false)) (Q F (p true))) (hB : RankOne B)
    (he : ∀ i j a b, Q F (B (i,a) (j,b)) = Q F (p i) * Q F (p j) * Q F (A a b)) :
    Splits F A := by
  let := domain F (by omega)
  obtain ⟨x,y,h⟩ := hB.factor
  have hx (i j a b) : Q F (x (i,a)) * Q F (y (j,b)) =
      Q F (p i) * Q F (p j) * Q F (A a b) := by rw [← map_mul, ← h, he]
  exact hp.divide (A := fun i j => Q F (A i j))
    (x := fun a => Q F (x (false,a))) (y := fun b => Q F (y (false,b)))
    (x' := fun a => Q F (x (true,a))) (y' := fun b => Q F (y (true,b)))
    (hx false false) (hx true false) (hx false true)

end NcCubic.Paper.Polar.Formal
