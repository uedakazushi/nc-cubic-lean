/- The local coefficient evaluated at any first-order test vectors is
the bordered determinant, with the Euler column in slot zero. -/
module
public import NcCubic.PaperLogSectionsLocal

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory LowTwist
open LowTwist.Variety (coeff)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ}
    {U : X.Opens} (d : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(X,U))

def matrix (P : Probe (coeff f U) p) : Matrix (Fin (p+1)) (Fin (p+1)) ℂ :=
  Matrix.of fun i => Fin.cons ((d i : ℂ) * P.ev (q i)) (fun j => (P.jet j (q i)).snd)

theorem localForm_probe (hU : IsAffineOpen U) (P : Probe (coeff f U) p) :
    (affineComparison f p).atProbe hU P (localForm f d q) = (matrix f d q P).det := by
  let := P.ev.toAlgebra
  rw [Comparison.atProbe,localForm,map_sum,map_sum,Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (matrix f d q P).submatrix i.succAbove Fin.succ =
      Matrix.of fun l j => (P.jet j (q (i.succAbove l))).snd := by
    ext l j
    simp only [matrix,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ]
  rw [hm,map_zsmul,map_zsmul,map_smul ((affineComparison f p).equiv U hU),
    Comparison.basic,Probe.value_smul,Probe.value_wedge,
    map_mul,map_natCast,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  simp only [matrix,Matrix.of_apply,Fin.cons_zero,mul_assoc]

end NcCubic.Paper.Log.Sections
