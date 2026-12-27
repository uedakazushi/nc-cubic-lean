/- Chart equations become a finite collection of homogeneous
equations. Their linear unknowns are a matrix and multipliers of
the original cubic. No cancellation in the base ring is used. -/
module
public import NcCubic.PolarLinearForm
public import NcCubic.PolarSaturation
public import NcCubic.PolarMovingSystem

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.FiniteSystem
open Family MvPolynomial
open SchemeAut (transformed)
set_option backward.isDefEq.respectTransparency false
variable {n d : ℕ} {A B : Type} [CommRing A] [CommRing B]
    (F : Equation (n+1) A) (W : Fin (n+1) → Fin (n+1) → Form (n+1) A)
    (H : Fin (n+1) → Form (n+1) A)
    (hN : 3 ≤ n+1) (hW : ∀ i j, (W i j).IsHomogeneous d)
    (hH : ∀ i, (H i).IsHomogeneous d)
    (w : ∀ i, Fin (n+1) → F.Chart i) (b : ∀ i, F.Chart i)
    (eW : ∀ i j, F.chart i (W i j) = w i j) (eH : ∀ i, F.chart i (H i) = b i)

include hN hW hH eW eH in
theorem equations_iff (M : GLN (n+1) A) :
    Equations F w b M ↔ ∀ i j, F.form ∣ difference W H M.val i j := by
  unfold Equations
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [F.dvd_iff_single_chart hN i (degree W H hW hH M.val i j),difference,
    map_sub,map_mul,map_mul,eW,eH,sub_eq_zero]

include hN hW hH eW eH in
theorem lift_solution (r : A →+* B) (hr : Function.Surjective r) (M : GLN (n+1) B)
    (hm : Equations (F.base r) (fun i j => F.baseChart r i (w i j))
      (fun i => F.baseChart r i (b i)) M) :
    ∃ x : Input (n+1) A, x.1.map r = M.val ∧ ∀ a, r (system F W H d x a) = 0 := by
  have hv := (equations_iff (F.base r) (fun i j => map r (W i j)) (fun i => map r (H i))
    hN (fun i j => (hW i j).map r) (fun i => (hH i).map r)
    (fun i j => F.baseChart r i (w i j)) (fun i => F.baseChart r i (b i))
    (fun i j => by rw [← F.baseChart_chart,eW]) (fun i => by rw [← F.baseChart_chart,eH]) M).mp hm
  have mat (i j) := hr (M.val i j)
  choose m hm' using mat
  let P : Mat (n+1) A := Matrix.of m
  have he : P.map r = M.val := by ext i j; exact hm' i j
  have aux (i j : Fin (n+1)) : ∃ Q : Form (n+1) A,
      map r (difference W H P i j - F.form * Q) = 0 := by
    obtain ⟨q,hq⟩ := hv i j
    obtain ⟨Q,hQ⟩ := map_surjective r hr q
    refine ⟨Q,?_⟩
    simp only [map_sub,map_mul,difference,linear_map,he,hQ,sub_eq_zero]
    exact hq
  choose q hq using aux
  refine ⟨(P,q),he,?_⟩
  rintro ⟨i,j,a⟩
  change r ((difference W H P i j - F.form * q i j).coeff a) = 0
  rw [← coeff_map,hq]
  rfl

end NcCubic.Paper.Moving.FiniteSystem
