/- All relative skew biderivations on a chart algebra and their
determination by the coordinate functions. -/
module
public import NcCubic.PaperFamilyDirectional
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

structure Biderivation (F : Equation N A) (i : Fin N) where
  op : F.Chart i → F.Chart i → F.Chart i
  skew : ∀ x y, op y x = - op x y
  const : ∀ a y, op (F.chart i (C a)) y = 0
  add : ∀ x y z, op (x+y) z = op x z + op y z
  leibniz : ∀ x y z, op (x*y) z = x * op y z + y * op x z

namespace Biderivation
variable {F : Equation N A} {i : Fin N} (B : Biderivation F i)

def entry (a b : Fin N) := B.op (F.chart i (X a)) (F.chart i (X b))

theorem entry_skew (a b : Fin N) : B.entry b a = - B.entry a b := B.skew _ _

theorem entry_vanish (a : Fin N) : B.entry i a = 0 := by
  rw [entry,F.chart_self,← (F.chart i).map_one,← (C (σ := Fin N)).map_one,B.const]

theorem add_right (x y z : F.Chart i) : B.op x (y+z) = B.op x y + B.op x z := by
  rw [B.skew _ x,B.add,B.skew y x,B.skew z x]
  ring

theorem sub (x y z : F.Chart i) : B.op (x-y) z = B.op x z - B.op y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← B.add,sub_add_cancel]

theorem sub_right (x y z : F.Chart i) : B.op x (y-z) = B.op x y - B.op x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← B.add_right,sub_add_cancel]

theorem leibniz_right (x y z : F.Chart i) : B.op x (y*z) = y * B.op x z + z * B.op x y := by
  rw [B.skew _ x,B.leibniz,B.skew y x,B.skew z x]
  ring

theorem const_right (x : F.Chart i) (a : A) : B.op x (F.chart i (C a)) = 0 := by
  rw [B.skew,B.const,neg_zero]

theorem zero_right (x : F.Chart i) : B.op x 0 = 0 := by
  simpa using B.const_right x 0

theorem expansion (z : F.Chart i) (p : Form N A) :
    B.op (F.chart i p) z = direction (F.chart i) (fun a => B.op (F.chart i (X a)) z) p := by
  apply direction_formula (F.chart i) (fun p => B.op (F.chart i p) z) (fun a => B.const a z)
  · intro p q
    rw [map_add,B.add]
  · intro p q
    rw [map_mul,B.leibniz]

theorem expansion_right (a : Fin N) (q : Form N A) :
    B.op (F.chart i (X a)) (F.chart i q) = direction (F.chart i) (B.entry a) q := by
  apply direction_formula (F.chart i) (fun p => B.op (F.chart i (X a)) (F.chart i p))
    (fun c => B.const_right _ c)
  · intro p r
    rw [map_add,B.add_right]
  · intro p r
    rw [map_mul,B.leibniz_right]

theorem formula (p q : Form N A) :
    B.op (F.chart i p) (F.chart i q) = pairing (F.chart i) B.entry p q := by
  rw [B.expansion]
  simp only [pairing,B.expansion_right]

theorem tangent (a : Fin N) : direction (F.chart i) (B.entry a) F.form = 0 := by
  rw [← B.expansion_right,F.chart_form,B.zero_right]

@[ext] theorem ext {B D : Biderivation F i}
    (h : ∀ a b, B.entry a b = D.entry a b) : B = D := by
  have he : B.entry = D.entry := funext fun a => funext (h a)
  have hop : B.op = D.op := by
    funext x y
    obtain ⟨p,rfl⟩ := F.chart_surjective i x
    obtain ⟨q,rfl⟩ := F.chart_surjective i y
    rw [B.formula,D.formula,he]
  cases B
  cases D
  congr

end Biderivation
end NcCubic.Paper.Family
