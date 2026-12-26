/- Coordinates on (GL × Gₘ)/{(sI,s³)}.  They consist of the
mixed matrix coefficients and the two weighted third tensor powers.
In particular the formulas below make sense before any passage to
geometric points. -/
module
public import NcCubic.PaperFamilyChange
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
open scoped Matrix
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

abbrev Entry (N : ℕ) := Fin N × Fin N
abbrev Vars (N : ℕ) := (Entry N × Entry N) ⊕ (Bool × Entry N × Entry N × Entry N)
abbrev Tuple (N : ℕ) (A : Type) := Vars N → A
abbrev Poly (N : ℕ) := MvPolynomial (Vars N) ℂ

def mixed (x : Tuple N A) (i j : Entry N) := x (.inl (i,j))
def third (x : Tuple N A) (b : Bool) (i j k : Entry N) := x (.inr (b,i,j,k))

omit [CommRing A] in
theorem tuple_ext {x y : Tuple N A} (h : ∀ i j, mixed x i j = mixed y i j)
    (k : ∀ b i j l, third x b i j l = third y b i j l) : x = y := by
  funext v
  rcases v with ⟨i,j⟩ | ⟨b,i,j,l⟩
  exact h _ _
  exact k _ _ _ _

def direct (g : Change N A) (b : Bool) : Matrix (Fin N) (Fin N) A :=
  if b then g.1.val else (g.1⁻¹.val)ᵀ

def entry (g : Change N A) (b : Bool) (i : Entry N) : A := direct g b i.1 i.2

def weight (g : Change N A) (b : Bool) : A := if b then ↑g.2⁻¹ else ↑g.2

def raw (g : Change N A) : Tuple N A
  | .inl (i,j) => entry g true i * entry g false j
  | .inr (b,i,j,k) => weight g b * entry g b i * entry g b j * entry g b k

variable (g h : Change N A)

theorem mixed_raw (i j : Entry N) :
    mixed (raw g) i j = entry g true i * entry g false j := rfl

theorem third_raw (b : Bool) (i j k : Entry N) :
    third (raw g) b i j k = weight g b * entry g b i * entry g b j * entry g b k := rfl

theorem weight_mul (b : Bool) :
    weight (g*h) b = weight g b * weight h b := by
  cases b <;> simp [weight,mul_comm]

theorem direct_mul (b : Bool) :
    direct (g*h) b = direct g b * direct h b := by
  cases b <;> simp [direct,Matrix.transpose_mul]

theorem entry_mul (b : Bool) (i : Entry N) :
    entry (g*h) b i = ∑ l, entry g b (i.1,l) * entry h b (l,i.2) := by
  simp only [entry,direct_mul,Matrix.mul_apply]

theorem raw_base (f : A →+* B) :
    raw (Change.base f g) = f ∘ raw g := by
  apply tuple_ext
  · intro i j
    change _ = f (mixed (raw g) i j)
    rw [mixed_raw,mixed_raw,map_mul]
    rfl
  · intro b i j k
    change _ = f (third (raw g) b i j k)
    simp only [third_raw,map_mul]
    cases b <;> rfl

theorem entry_center (u : Aˣ) (i : Entry N) (b : Bool) :
    entry (Change.center N u) b i =
      if i.1 = i.2 then (if b then (u : A) else ↑u⁻¹) else 0 := by
  cases b <;> simp [entry,direct,Change.center,← map_inv,scalar_entry,Matrix.diagonal_apply,eq_comm]

theorem raw_center (u : Aˣ) : raw (Change.center N u) = raw (1 : Change N A) := by
  have he : (1 : Change N A) = Change.center N (1 : Aˣ) := by simp [Change.center]; rfl
  rw [he]
  apply tuple_ext
  · intro i j
    simp only [mixed_raw,entry_center,Bool.false_eq_true,ite_false,ite_true]
    split_ifs <;> simp
  · intro b i j k
    have hw (v : Aˣ) : weight (Change.center N v) b *
        (if b then (v : A) else ↑v⁻¹)^3 = 1 := by
      cases b
      · change ↑(v^3) * (↑v⁻¹ : A)^3 = 1
        rw [← Units.val_pow_eq_pow_val,inv_pow,Units.mul_inv]
      · change ↑(v^3)⁻¹ * (v : A)^3 = 1
        rw [← Units.val_pow_eq_pow_val,Units.inv_mul]
    simp only [third_raw,entry_center]
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> by_cases hk : k.1 = k.2 <;>
      simp only [hi,hj,hk,ite_true,ite_false,mul_zero,zero_mul]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using (hw u).trans (hw 1).symm

end NcCubic.Paper.RelativeGroup
