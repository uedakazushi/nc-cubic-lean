/- Euler correction for the actual bracket of ratios on chart rings. -/
module
public import NcCubic.PaperFamilySlice
public import NcCubic.PaperFamilyRepresentation
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Biderivation
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] {F : Equation N A} {i : Fin N}
  (B : Biderivation F i) (q : Pair N A)
  (he : ∀ a b, B.entry a b = F.chart i (eulerWedge2 q i a b))

include he

theorem slice_entry (a b : Fin N) : B.entry a b =
    slicePair (fun k => F.chart i (X k)) (fun j k => F.chart i (q j k)) i a b := by
  rw [he,eulerWedge2,map_add,map_sub,map_mul,map_mul,map_mul,F.chart_self,one_mul]
  rfl

theorem slice_hamiltonian (hd : ∀ a b, (q a b).IsHomogeneous 2)
    (a b c : Fin N) :
    B.op (F.chart i (X a)) (F.chart i (q b c)) =
      sliceHamiltonian (fun k => F.chart i (X k)) (fun j k => F.chart i (q j k))
        (fun l j k => F.chart i (tripleH q l j k)) i a b c := by
  have hx : ∑ k, F.chart i (X k) * F.chart i (pderiv k (q b c)) =
      2 * F.chart i (q b c) := by
    simp only [← map_mul,← map_sum,(hd b c).sum_X_mul_pderiv,nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [map_mul,map_ofNat]
  rw [B.expansion_right,direction,sliceHamiltonian]
  have hmul : 2 * F.chart i (q i a) * F.chart i (q b c) =
      F.chart i (q i a) * ∑ k, F.chart i (X k) * F.chart i (pderiv k (q b c)) := by
    rw [hx]; ring
  rw [hmul]
  simp only [tripleH,hamiltonian,map_sum,map_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [B.slice_entry q he,slicePair]
  ring

theorem slice_double (hd : ∀ a b, (q a b).IsHomogeneous 2) (a b c : Fin N) :
    B.op (F.chart i (X a)) (B.entry b c) =
      sliceDouble (fun k => F.chart i (X k)) (fun j k => F.chart i (q j k))
        (fun l j k => F.chart i (tripleH q l j k)) i a b c := by
  rw [B.slice_entry q he b c,slicePair,B.add_right,B.sub_right,
    B.leibniz_right,B.leibniz_right,B.slice_hamiltonian q he hd,
    B.slice_hamiltonian q he hd,B.slice_hamiltonian q he hd]
  unfold sliceDouble
  rw [← B.slice_entry q he a b,← B.slice_entry q he a c]
  rfl

theorem slice_jacobiator (hs : ∀ a b, q b a = -q a b)
    (hd : ∀ a b, (q a b).IsHomogeneous 2) (a b c : Fin N) :
    B.jacobiator (F.chart i (X a)) (F.chart i (X b)) (F.chart i (X c)) =
      F.chart i (eulerWedge3 (cyclic q q) i a b c) := by
  let x := fun k => F.chart i (X k)
  let r := fun j k => F.chart i (q j k)
  let h := fun l j k => F.chart i (tripleH q l j k)
  have hr (a b : Fin N) : r b a = -r a b := by simp only [r,hs a b,map_neg]
  have hh (a b c : Fin N) : h a c b = -h a b c := by
    simp only [h,tripleH_swap q hs a b c,map_neg]
  have hc (a b c : Fin N) : sumCyclic h a b c = F.chart i (cyclic q q a b c) := by
    rw [← sumCyclic_tripleH]
    simp only [sumCyclic,h,map_add]
  change B.op (F.chart i (X a)) (B.entry b c) + B.op (F.chart i (X b)) (B.entry c a) +
    B.op (F.chart i (X c)) (B.entry a b) = _
  rw [B.slice_double q he hd,B.slice_double q he hd,B.slice_double q he hd]
  change sumCyclic (sliceDouble x r h i) a b c = _
  rw [slice_identity _ _ _ _ _ _ _ hr hh,hc,hc,hc,hc]
  simp only [x,eulerWedge3,map_add,map_sub,map_mul,F.chart_self,one_mul]

end NcCubic.Paper.Family.Biderivation
