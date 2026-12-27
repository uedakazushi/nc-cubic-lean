/- The logarithmic formula on an affine open on which the
coordinates are units. If dᵢ = c wᵢ with w₀ = 1, the ratios are
qᵢ / q₀^{wᵢ}, and the scalar from the first Euler slot is c. -/
module
public import NcCubic.PaperLogSectionsDLogNormal

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ} {U : X.Opens}

section Ratios
variable {R : Type} [CommRing R] (w : Fin (p+1) → ℕ) (q u : Fin (p+1) → R)

def ratio (i : Fin p) : R := u 0 ^ w i.succ * q i.succ

def ratioInv (i : Fin p) : R := q 0 ^ w i.succ * u i.succ

theorem ratio_mul_inv (hu : ∀ i, q i * u i = 1) (i : Fin p) :
    ratio w q u i * ratioInv w q u i = 1 := by
  rw [ratio,ratioInv,mul_mul_mul_comm,← mul_pow,mul_comm (u 0),hu,hu,one_pow,one_mul]

theorem ratio_product (hu : ∀ i, q i * u i = 1) (hw : w 0 = 1) :
    (∏ i, q i) * ∏ j, ratioInv w q u j = q 0 ^ (∑ i, w i) := by
  rw [Fin.prod_univ_succ,Fin.sum_univ_succ,hw,pow_add,pow_one,mul_assoc,← Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  refine congrArg (q 0 * ·) (Finset.prod_congr rfl fun j _ => ?_)
  rw [ratioInv,mul_left_comm,hu,mul_one]

end Ratios

theorem localForm_log (hU : IsAffineOpen U) (d w : Fin (p+1) → ℕ) (c : ℕ)
    (hd : ∀ j, d j = c * w j) (hw : w 0 = 1)
    (q u : Fin (p+1) → Γ(X,U)) (hu : ∀ i, q i * u i = 1) :
    localForm f d q = ((c : Γ(X,U)) * ∏ i, q i) •
      logWedge f (ratio w q u) (ratioInv w q u) := by
  rw [localForm_weights f d w q c hd,localForm_normalized f hU w q (u 0) (hu 0) hw,
    logWedge_eq,smul_smul,smul_smul,mul_assoc,ratio_product _ _ _ hu hw]
  rfl

end NcCubic.Paper.Log.Sections
