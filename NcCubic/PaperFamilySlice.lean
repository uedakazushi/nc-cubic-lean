/- The homogeneous Jacobiator in an affine slice. These polynomial
identities are independent of the equation of the hypersurface. -/
module
public import NcCubic.PaperFamilyJacobiLift
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A]

def slicePair (x : Fin N → A) (r : Fin N → Fin N → A) (i a b : Fin N) :=
  r a b - x a * r i b + x b * r i a

def sliceHamiltonian (x : Fin N → A) (r : Fin N → Fin N → A)
    (h : Array3 N A) (i a b c : Fin N) :=
  h a b c - x a * h i b c + 2 * r i a * r b c

def sliceDouble (x : Fin N → A) (r : Fin N → Fin N → A)
    (h : Array3 N A) (i a b c : Fin N) :=
  sliceHamiltonian x r h i a b c -
    (x b * sliceHamiltonian x r h i a i c + r i c * slicePair x r i a b) +
    (x c * sliceHamiltonian x r h i a i b + r i b * slicePair x r i a c)

def sumCyclic (h : Array3 N A) (a b c : Fin N) := h a b c + h b c a + h c a b

theorem slice_identity (x : Fin N → A) (r : Fin N → Fin N → A)
    (h : Array3 N A) (i a b c : Fin N)
    (hr : ∀ a b, r b a = - r a b) (hh : ∀ a b c, h a c b = - h a b c) :
    sumCyclic (sliceDouble x r h i) a b c =
    sumCyclic h a b c - x a * sumCyclic h i b c +
    x b * sumCyclic h i a c - x c * sumCyclic h i a b := by
  simp only [sumCyclic,sliceDouble,sliceHamiltonian,slicePair]
  rw [hr a b,hr a c,hr b c,hh b i c,hh a i c,hh a i b,hh i a c]
  ring

def hamiltonian (q : Pair N A) (a : Fin N) (p : Form N A) :=
  ∑ k, q a k * pderiv k p

def tripleH (q : Pair N A) (a b c : Fin N) := hamiltonian q a (q b c)

theorem tripleH_swap (q : Pair N A) (hs : ∀ a b, q b a = -q a b)
    (a b c : Fin N) : tripleH q a c b = - tripleH q a b c := by
  simp only [tripleH,hamiltonian,hs b c,map_neg,mul_neg,Finset.sum_neg_distrib]

theorem sumCyclic_tripleH (q : Pair N A) (a b c : Fin N) :
    sumCyclic (tripleH q) a b c = cyclic q q a b c := by
  simp only [sumCyclic,tripleH,hamiltonian,cyclic,Finset.sum_add_distrib]

theorem wedge_identity (J : TripleForm N A) (i a b c d : Fin N) :
    X i * eulerWedge3 J a b c d =
      X a * eulerWedge3 J i b c d - X b * eulerWedge3 J i a c d +
      X c * eulerWedge3 J i a b d - X d * eulerWedge3 J i a b c := by
  simp only [eulerWedge3]
  ring

end NcCubic.Paper.Family
