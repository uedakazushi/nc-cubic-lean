/- Comparing chart biderivations after restricting one of them.
Equality on the coordinate functions suffices. -/
module
public import NcCubic.PaperFamilyLinear
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open Family MvPolynomial
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} {A R : Type} [CommRing A] [CommRing R] {F : Equation N A} {i j : Fin N}

/-- An extension of a chart biderivation along an algebra map,
expressed without fixing a particular model for the target algebra. -/
structure Restriction (B : Biderivation F i) (s : F.Chart i →+* R) where
  op : R → R → R
  skew : ∀ x y, op y x = -op x y
  add : ∀ x y z, op (x+y) z = op x z + op y z
  leibniz : ∀ x y z, op (x*y) z = x * op y z + y * op x z
  rel : ∀ a z, op (s (F.chart i (C a))) z = 0
  restrict : ∀ p q, op (s p) (s q) = s (B.op p q)

namespace Restriction
variable {B : Biderivation F i} {s : F.Chart i →+* R} (D : Restriction B s)

theorem leibniz_right (x y z : R) :
    D.op x (y*z) = y * D.op x z + z * D.op x y := by
  rw [D.skew _ x,D.leibniz,D.skew y x,D.skew z x]
  ring

theorem ratio_rule (w x y : R) (hw : D.op w w = 0) :
    w^3 * D.op x y =
      w * D.op (w*x) (w*y) - w*x * D.op w (w*y) + w*y * D.op w (w*x) := by
  rw [D.leibniz,D.leibniz_right,D.leibniz_right,D.leibniz_right,hw,D.skew w x]
  ring

theorem denominator [Algebra ℂ A] (v x y : F.Chart i) (a b : R)
    (hx : s x = s v * a) (hy : s y = s v * b) :
    s v ^ 3 * D.op a b = s (v * B.op x y - x * B.op v y + y * B.op v x) := by
  have hv : D.op (s v) (s v) = 0 := by
    rw [D.restrict,two_cancel (B.skew v v),map_zero]
  rw [D.ratio_rule _ _ _ hv,← hx,← hy,D.restrict,D.restrict,D.restrict,map_add,map_sub,
    map_mul,map_mul,map_mul]

variable (C' : Biderivation F j) (t : F.Chart j →+* R)
    (hc : ∀ a, s (F.chart i (C a)) = t (F.chart j (C a)))

include hc in
theorem op_of_coordinates (y : F.Chart j)
    (he : ∀ k, D.op (t (F.chart j (X k))) (t y) = t (C'.op (F.chart j (X k)) y))
    (x : F.Chart j) : D.op (t x) (t y) = t (C'.op x y) := by
  obtain ⟨p,rfl⟩ := F.chart_surjective j x
  induction p using MvPolynomial.induction_on with
  | C a => rw [← hc,D.rel,C'.const,map_zero]
  | add p q hp hq => rw [map_add,map_add,D.add,C'.add,map_add,hp,hq]
  | mul_X p k hp => rw [map_mul,map_mul,D.leibniz,C'.leibniz,map_add,map_mul,map_mul,hp,he]

include hc in
theorem op_of_entries
    (he : ∀ k l, D.op (t (F.chart j (X k))) (t (F.chart j (X l))) = t (C'.entry k l))
    (x y : F.Chart j) : D.op (t x) (t y) = t (C'.op x y) := by
  apply D.op_of_coordinates C' t hc y _ x
  intro k
  rw [D.skew,C'.skew,map_neg,D.op_of_coordinates C' t hc _ (fun l => he l k)]

end Restriction
end NcCubic.Paper.SchemeAut
