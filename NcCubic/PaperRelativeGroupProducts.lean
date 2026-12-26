/- Composition and inversion in the weighted matrix coordinates. -/
module
public import NcCubic.PaperRelativeGroupCoordinates
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def compose (x y : Tuple N A) : Tuple N A
  | .inl (i,j) =>
    ∑ a, ∑ b, mixed x (i.1,a) (j.1,b) * mixed y (a,i.2) (b,j.2)
  | .inr (d,i,j,k) =>
    ∑ a, ∑ b, ∑ c, third x d (i.1,a) (j.1,b) (k.1,c) * third y d (a,i.2) (b,j.2) (c,k.2)

def inverse (x : Tuple N A) : Tuple N A
  | .inl (i,j) => mixed x j.swap i.swap
  | .inr (d,i,j,k) => third x (!d) i.swap j.swap k.swap

theorem compose_base (f : A →+* B) (x y : Tuple N A) :
    f ∘ compose x y = compose (f ∘ x) (f ∘ y) := by
  funext v
  rcases v with ⟨i,j⟩ | ⟨b,i,j,k⟩ <;>
    simp only [Function.comp_apply,compose,map_sum,map_mul,mixed,third]

theorem inverse_base (f : A →+* B) (x : Tuple N A) :
    f ∘ inverse x = inverse (f ∘ x) := by
  funext v
  cases v <;> rfl

theorem raw_mul (g h : Change N A) : raw (g*h) = compose (raw g) (raw h) := by
  funext v
  rcases v with ⟨i,j⟩ | ⟨b,i,j,k⟩
  · simp only [compose,mixed_raw,raw,entry_mul]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [compose,third_raw,raw,entry_mul,weight_mul]
    conv_lhs => lhs; lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring

theorem raw_inv (g : Change N A) : raw g⁻¹ = inverse (raw g) := by
  funext v
  rcases v with ⟨i,j⟩ | ⟨b,i,j,k⟩
  · simp [inverse,mixed_raw,raw,entry,direct,mul_comm]
  · cases b <;> simp [inverse,third_raw,raw,entry,direct,weight]

theorem raw_mul_center (g : Change N A) (u : Aˣ) :
    raw (g * Change.center N u) = raw g := by
  rw [raw_mul,raw_center,← raw_mul,mul_one]

end NcCubic.Paper.RelativeGroup
