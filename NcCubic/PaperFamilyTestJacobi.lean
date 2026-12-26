/- The genuine Jacobi identity on arbitrary chart functions is detected
by the threefold iterated bracket of coordinate functions. -/
module
public import NcCubic.PaperFamilyBiderivation
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Biderivation
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A] {F : Equation N A} {i : Fin N}
    (B : Biderivation F i)

def jacobiator (x y z : F.Chart i) :=
  B.op x (B.op y z) + B.op y (B.op z x) + B.op z (B.op x y)

def Poisson : Prop := ∀ x y z, B.jacobiator x y z = 0

theorem jacobiator_cyclic (x y z : F.Chart i) :
    B.jacobiator y z x = B.jacobiator x y z := by
  unfold jacobiator
  ring

theorem jacobiator_const (a : A) (x y : F.Chart i) :
    B.jacobiator (F.chart i (C a)) x y = 0 := by
  simp only [jacobiator,B.const,B.const_right,B.zero_right,add_zero]

theorem jacobiator_add (x y z w : F.Chart i) :
    B.jacobiator (x+y) z w = B.jacobiator x z w + B.jacobiator y z w := by
  simp only [jacobiator,B.add,B.add_right]
  ring

theorem jacobiator_leibniz (x y z w : F.Chart i) :
    B.jacobiator (x*y) z w = x * B.jacobiator y z w + y * B.jacobiator x z w := by
  simp only [jacobiator,B.leibniz,B.leibniz_right,B.add_right]
  rw [B.skew x z,B.skew x w,B.skew y z,B.skew y w]
  ring

theorem jacobiator_ext (y z : F.Chart i)
    (h : ∀ a, B.jacobiator (F.chart i (X a)) y z = 0) (x : F.Chart i) :
    B.jacobiator x y z = 0 := by
  obtain ⟨p,rfl⟩ := F.chart_surjective i x
  induction p using MvPolynomial.induction_on with
  | C a => exact B.jacobiator_const _ _ _
  | add p q hp hq => rw [map_add,B.jacobiator_add,hp,hq,add_zero]
  | mul_X p j hp => rw [map_mul,B.jacobiator_leibniz,h,hp,mul_zero,mul_zero,add_zero]

theorem poisson_iff : B.Poisson ↔ ∀ a b c,
    B.jacobiator (F.chart i (X a)) (F.chart i (X b)) (F.chart i (X c)) = 0 := by
  refine ⟨fun h _ _ _ => h _ _ _,fun h x y z => ?_⟩
  apply B.jacobiator_ext
  intro a
  rw [← B.jacobiator_cyclic]
  apply B.jacobiator_ext
  intro b
  rw [← B.jacobiator_cyclic]
  apply B.jacobiator_ext
  intro c
  rw [← B.jacobiator_cyclic,h]

end NcCubic.Paper.Family.Biderivation
