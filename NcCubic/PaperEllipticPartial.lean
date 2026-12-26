/- Tangent coordinates on the normalized slice. The corrected partial
derivatives are dual to the four retained coordinate differentials. -/
module

public import NcCubic.PaperEllipticFrame

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial
open Degeneracy (differential differential_apply differential_X chartCovector fiberTangent)
open Join (slot)

abbrev Labels := Unit ⊕ Fin 3

def retained (s t : Fin 2) (w : Fin 3) : Labels → Coord :=
  Sum.elim (fun _ => slot s w) (slot t)

variable {R : Type} [Field R] (g : Forms) (φ : S →+* R)

/-- Differentiate along the chart, eliminating b via the equation of X. -/
def derivAt (b i : Coord) (p : S) :=
  φ (pderiv i p) - φ (pderiv i (equation g)) / φ (pderiv b (equation g)) * φ (pderiv b p)

def vector (b i : Coord) : Coord → R :=
  Pi.single i 1 - (φ (pderiv i (equation g)) / φ (pderiv b (equation g))) • Pi.single b 1

theorem derivAt_tangent (b i : Coord) (p : S) :
    differential φ p (vector g φ b i) = derivAt g φ b i p := by
  have e (j : Coord) : differential φ p (Pi.single j 1) = φ (pderiv j p) :=
    single_one_dotProduct j (fun a => φ (pderiv a p))
  rw [vector,map_sub,map_smul,e,e,smul_eq_mul]
  rfl

theorem derivAt_eq_zero (b i : Coord) (hb : φ (pderiv b (equation g)) ≠ 0) :
    derivAt g φ b i (equation g) = 0 := by
  rw [derivAt,div_mul_cancel₀ _ hb,sub_self]

theorem derivAt_X (b i j : Coord) (hj : j ≠ b) :
    derivAt g φ b i (X j) = if j = i then 1 else 0 := by
  simp [derivAt,pderiv_X,hj,Pi.single_apply,apply_ite φ]

variable {g φ} {s t : Fin 2} {a w b : Fin 3} (hf : Frame g φ s t a w b)
namespace Frame
include hf

theorem retained_injective : Function.Injective (retained s t w) := by
  rintro (⟨⟩|i) (⟨⟩|j) h
  all_goals simp [retained,slot,hf.different,hf.different.symm] at h ⊢
  exact h

theorem retained_ne {j : Fin 3} (hj : w ≠ j) (i : Labels) :
    retained s t w i ≠ slot s j := by
  cases i <;> simp [retained,slot,hj,hf.different.symm]

theorem tangent (i : Labels) :
    vector g φ (slot s b) (retained s t w i) ∈ fiberTangent φ (slot s a) (equation g) := by
  constructor
  · change chartCovector _ (vector g φ _ _) = 0
    rw [← differential_X,derivAt_tangent,derivAt_X _ _ _ _ _
      (fun e => hf.ab (Join.slot_inj s e)),ite_eq_right (hf.retained_ne hf.wa i).symm]
  · change differential φ (equation g) (vector g φ _ _) = 0
    rw [derivAt_tangent,derivAt_eq_zero _ _ _ _ hf.implicit]

theorem dual (i j : Labels) :
    vector g φ (slot s b) (retained s t w i) (retained s t w j) =
      if j = i then 1 else 0 := by
  change chartCovector _ (vector g φ _ _) = _
  rw [← differential_X,derivAt_tangent,derivAt_X _ _ _ _ _ (hf.retained_ne hf.wb j)]
  simp only [hf.retained_injective.eq_iff]

theorem determines (v : Coord → R)
    (hv : v ∈ fiberTangent φ (slot s a) (equation g)) (he : ∀ i, v (retained s t w i) = 0) :
    v = 0 := by
  have hz (j : Coord) (hj : j ≠ slot s b) : v j = 0 := by
    rcases j with ⟨r,i⟩ | i
    · by_cases h : r = s
      · subst r
        by_cases hi : i = a
        · subst i
          exact hv.1
        have hw : i = w := by
          have hb : i ≠ b := fun e => hj (by rw [e]; rfl)
          have := hf.ab
          have := hf.wb
          have := hf.wa
          omega
        subst i
        exact he (.inl ())
      · have : r = t := by have := hf.different; omega
        subst r
        exact he (.inr i)
    · exact Fin.elim0 i
  have hd : differential φ (equation g) v = 0 := hv.2
  rw [differential_apply,Finset.sum_eq_single (slot s b)] at hd
  · ext j
    rcases eq_or_ne j (slot s b) with rfl|h
    · exact (mul_eq_zero.mp hd).resolve_right hf.implicit
    · exact hz j h
  · exact fun j _ h => mul_eq_zero_of_left (hz j h) _
  · simp

end Frame
end NcCubic.Paper.Split
