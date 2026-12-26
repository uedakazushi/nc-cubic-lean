/- Alternate an arbitrary polynomial lift of a cubic section. -/
module
public import NcCubic.PaperFamilyUniqueness
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def alternate (c : A) (T : TripleForm N A) : TripleForm N A :=
  fun a b d => C c * (T a b d + T b d a + T d a b - T b a d - T a d b - T d b a)

theorem alternate_alternating (c : A) (T : TripleForm N A) :
    Alternating (alternate c T) := by
  constructor <;> intro a b d <;> simp only [alternate] <;> ring

theorem alternate_degree (c : A) (T : TripleForm N A)
    (hd : ∀ a b d, (T a b d).IsHomogeneous 3) (a b d : Fin N) :
    (alternate c T a b d).IsHomogeneous 3 :=
  ((((((hd a b d).add (hd b d a)).add (hd d a b)).sub (hd b a d)).sub
    (hd a d b)).sub (hd d b a)).C_mul c

theorem alternate_eq (c : A) (hc : c * 6 = 1) (T : TripleForm N A)
    (e : Form N A →+* B) (S : Array3 N B) (hs : Alternating S)
    (he : ∀ a b d, e (T a b d) = S a b d) (a b d : Fin N) :
    e (alternate c T a b d) = S a b d := by
  have hc' : e (C c) * 6 = 1 := by
    simpa only [RingHom.comp_apply,map_mul,map_ofNat,map_one] using congrArg (e.comp C) hc
  simp only [alternate,map_mul,map_add,map_sub,he,hs.cycle a b d,hs.cycle b d a,
    hs.first a b d,hs.last a b d,hs.reverse a b d]
  calc
    _ = e (C c) * 6 * S a b d := by ring
    _ = S a b d := by rw [hc',one_mul]

end NcCubic.Paper.Family
