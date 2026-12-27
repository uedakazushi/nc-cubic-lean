/- Evaluation of the local Euler contraction when the first
coordinate has weight one and value one. -/
module
public import NcCubic.PaperLogSectionsDLogWedge

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ} {U : X.Opens}

open LowTwist.Variety (coeff)

theorem basicForm_zero (hU : IsAffineOpen U) (q : Fin p → Γ(X,U))
    (i : Fin p) (hi : q i = 1) : basicForm f p q = 0 := by
  let := (coeff f U).toAlgebra
  apply ((affineComparison f p).equiv U hU).injective
  rw [Comparison.basic,map_zero]
  apply (exteriorPower.ιMulti Γ(X,U) p).map_coord_zero i
  rw [Function.comp_apply,hi,Derivation.map_one_eq_zero]

theorem localForm_one (hU : IsAffineOpen U) (d : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(X,U))
    (hd : d 0 = 1) (hq : q 0 = 1) :
    localForm f d q = basicForm f p (fun i => q i.succ) := by
  rw [localForm,Finset.sum_eq_single 0]
  · simp [hd,hq]
  · intro i _ hi
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    rw [basicForm_zero f hU (fun l => q (i.succAbove l)) j (hj ▸ hq),smul_zero,smul_zero]
  · simp

theorem localForm_weights (d w : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(X,U)) (c : ℕ)
    (hd : ∀ j, d j = c * w j) :
    localForm f d q = (c : Γ(X,U)) • localForm f w q := by
  rw [localForm,localForm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd,Nat.cast_mul,mul_assoc,mul_smul,smul_comm]

theorem localForm_normalized (hU : IsAffineOpen U) (w : Fin (p+1) → ℕ)
    (q : Fin (p+1) → Γ(X,U)) (u : Γ(X,U)) (h : q 0 * u = 1) (hw : w 0 = 1) :
    localForm f w q = q 0 ^ (∑ i, w i) •
      basicForm f p (fun i => u ^ w i.succ * q i.succ) := by
  have hu := (mul_comm u (q 0)).trans h
  have he := localForm_one f hU w (fun i => u ^ w i * q i) hw (by simpa [hw] using hu)
  rw [localForm_scale f w q hU _ _ hu] at he
  rw [← he,smul_smul,← mul_pow,h,one_pow,one_smul]

end NcCubic.Paper.Log.Sections
