/- The conormal frame on the affine cone. Its determinant scales by
s, the sum of the degrees minus the number of equations. -/
module

public import NcCubic.PaperCIResidue
public import NcCubic.PaperVanishingReadout

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module Matrix MvPolynomial LowTwist LowTwist.Variety

variable {r n p : ℕ} (Z : Variety r n)

def excess : ℕ := ∑ i, (Z.d i - 1)

abbrev Orientation (p : ℕ) := Frame Z.Index (Idx r) p

def orientation (h : p + 2 = n) : Orientation Z p :=
  (Pi.basisFun ℂ (Idx r)).reindex (Fintype.equivOfCardEq (by
    simp [Idx,Variety.Index]
    have := Z.dimensions
    omega))

variable {Z} (x : Z.Point)

theorem independent : LinearIndependent ℂ (grad x).row := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  apply full_rank x c
  intro j
  simpa [Finset.sum_apply,grad,jac,aeval_eq_eval] using congrFun hc j

theorem tangency (v : Vec r) : v ∈ tangent x ↔ ∀ i, grad x i ⬝ᵥ v = 0 :=
  funext_iff

theorem pairing_scale (t : ℂ) (ht : t ≠ 0) (W : Z.Index → Vec r) :
    (pairing (grad (scale x t ht)).row W).det =
      t ^ excess Z * (pairing (grad x).row W).det := by
  have he (i : Z.Index) :
      (grad (scale x t ht)).row i = t ^ (Z.d i - 1) • (grad x).row i :=
    funext fun j => partial_scale x.coord t i j
  rw [excess,← Finset.prod_pow_eq_pow_sum,← det_mul_column]
  apply congrArg Matrix.det
  ext i j
  simp [pairing,he,smul_dotProduct]

theorem pairing_minor (e : Z.Index ↪ Idx r) :
    (pairing (grad x).row (δ ∘ e)).det =
      eval x.coord (minorMatrix Z.jac e).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [pairing,δ,grad,minorMatrix]

end NcCubic.Paper.Adjunction
