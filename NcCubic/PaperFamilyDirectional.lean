/- Coordinate formula for derivations with values in a test algebra,
and descent to the affine slice of a hypersurface. -/
module
public import NcCubic.PaperFamilyChart
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]
  (e : Form N A →+* B) (v : Fin N → B)

def direction (p : Form N A) := ∑ a, v a * e (pderiv a p)

theorem direction_X (j : Fin N) : direction e v (X j) = v j := by
  simp [direction,pderiv_X,Pi.single_apply,apply_ite]

theorem direction_C (a : A) : direction e v (C a) = 0 := by
  simp [direction]

theorem direction_add (p q : Form N A) :
    direction e v (p+q) = direction e v p + direction e v q := by
  simp only [direction,map_add,mul_add,Finset.sum_add_distrib]

theorem direction_sub (p q : Form N A) :
    direction e v (p-q) = direction e v p - direction e v q := by
  simp only [direction,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem direction_mul (p q : Form N A) :
    direction e v (p*q) = e p * direction e v q + e q * direction e v p := by
  simp only [direction,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem direction_formula (D : Form N A → B)
    (hc : ∀ a, D (C a) = 0)
    (ha : ∀ p q, D (p+q) = D p + D q)
    (hm : ∀ p q, D (p*q) = e p * D q + e q * D p) (p : Form N A) :
    D p = direction e (fun i => D (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [hc,direction_C]
  | add p q hp hq => rw [ha,hp,hq,direction_add]
  | mul_X p j hp => rw [hm,hp,direction_mul,direction_X]

variable {F : Equation N A} {i : Fin N}

theorem direction_descend {v : Fin N → F.Chart i}
    (hi : v i = 0) (hf : direction (F.chart i) v F.form = 0)
    {p q : Form N A} (h : F.chart i p = F.chart i q) :
    direction (F.chart i) v p = direction (F.chart i) v q := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq.mp h)
  apply sub_eq_zero.mp
  rw [← direction_sub,← he,direction_add,direction_mul,direction_mul,direction_sub,
    direction_X,hi,hf,F.chart_form,map_sub,F.chart_self,map_one]
  simp [direction]

/-- The coordinate bilinear expression, before passage to the quotient. -/
def pairing (Q : Fin N → Fin N → B) (p q : Form N A) :=
  direction e (fun a => direction e (Q a) q) p

theorem pairing_skew (Q : Fin N → Fin N → B) (hs : ∀ a b, Q b a = -Q a b)
    (p q : Form N A) : pairing e Q q p = -pairing e Q p q := by
  simp only [pairing,direction,Finset.sum_mul,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring

end NcCubic.Paper.Family
