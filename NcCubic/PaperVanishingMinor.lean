/- Polynomial projections to the tangent spaces of a complete
intersection, with the denominator (a maximal minor) left intact. -/
module

public import NcCubic.PaperVanishingRank

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open MvPolynomial Matrix

section
variable {ι σ R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    [Fintype σ] [CommRing R] (M : Matrix ι σ R) (e : ι ↪ σ)

abbrev minorMatrix := M.submatrix id e

def insertVec (u : ι → R) : σ → R := ∑ i, u i • Pi.single (e i) 1

omit [DecidableEq ι] in
theorem insertVec_dot (u : ι → R) (b : σ → R) :
    b ⬝ᵥ insertVec e u = (b ∘ e) ⬝ᵥ u := by
  rw [insertVec,dotProduct_sum]
  simp [dotProduct,Pi.single_apply,mul_comm]

omit [DecidableEq ι] in
theorem mul_insertVec (u : ι → R) : M *ᵥ insertVec e u = minorMatrix M e *ᵥ u :=
  funext fun _ => insertVec_dot e u _

def project (v : σ → R) : σ → R :=
  (minorMatrix M e).det • v - insertVec e ((minorMatrix M e).adjugate *ᵥ (M *ᵥ v))

theorem project_ker (v : σ → R) : M *ᵥ project M e v = 0 := by
  rw [project,mulVec_sub,mulVec_smul,mul_insertVec,mulVec_mulVec,
    mul_adjugate,smul_mulVec,one_mulVec,sub_self]

theorem project_eq {v : σ → R} (hv : M *ᵥ v = 0) :
    project M e v = (minorMatrix M e).det • v := by
  simp [project,hv,insertVec]

theorem annihilator {b : σ → R} (h : ∀ v : σ → R, M *ᵥ v = 0 → b ⬝ᵥ v = 0) :
    ((b ∘ e) ᵥ* (minorMatrix M e).adjugate) ᵥ* M = (minorMatrix M e).det • b := by
  ext a
  have ht := h _ (project_ker M e (Pi.single a 1))
  rw [project,dotProduct_sub,dotProduct_smul,insertVec_dot,
    dotProduct_mulVec,dotProduct_mulVec,sub_eq_zero] at ht
  simpa using ht.symm

end

namespace Variety
variable {r n : ℕ} {Z : Variety r n} (x : Z.Point)

def jac (Z : Variety r n) : Matrix Z.Index (Idx r) (S r) :=
  Matrix.of fun i j => pderiv j (Z.F i)

def grad : Matrix Z.Index (Idx r) ℂ := Z.jac.map (eval x.coord)

abbrev tangent : Submodule ℂ (Vec r) := LinearMap.ker (grad x).mulVecLin

theorem mem_tangent {v : Vec r} : v ∈ tangent x ↔ grad x *ᵥ v = 0 := Iff.rfl

theorem radial : x.coord ∈ tangent x := by
  rw [mem_tangent]
  ext i
  rw [mulVec,dotProduct_comm]
  simpa [dotProduct,grad,jac,x.zero] using
    congrArg (eval x.coord) (Z.presentation.homogeneous i).2.sum_X_mul_pderiv

theorem scale_tangent (t : ℂ) (ht : t ≠ 0) :
    tangent (scale x t ht) = tangent x := by
  ext v
  rw [mem_tangent,mem_tangent]
  have he (i : Z.Index) : (grad (scale x t ht) *ᵥ v) i =
      t^(Z.d i - 1) * (grad x *ᵥ v) i := by
    change ∑ j, eval (t • x.coord) (pderiv j (Z.F i)) * v j = _
    simp_rw [partial_scale,mul_assoc,← Finset.mul_sum]
    rfl
  rw [funext_iff,funext_iff]
  simp [he,ht]

theorem exists_minor : ∃ e : Z.Index ↪ Idx r,
    eval x.coord (minorMatrix Z.jac e).det ≠ 0 := by
  obtain ⟨e,he⟩ := ResidualZero.minor _ _ (full_rank x)
  refine ⟨e,?_⟩
  rw [RingHom.map_det]
  change (Matrix.of fun i j => aeval x.coord (pderiv (e j) (Z.F i))).det ≠ 0
  rw [← Matrix.det_transpose]
  exact he

end Variety
end NcCubic.Paper.LowTwist
