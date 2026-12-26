/- Identify the symmetric trilinear tensor of third derivatives,
its contraction rank, and the ambient matrix Hessian. -/
module

public import NcCubic.PaperHessianSplit
public import NcCubic.HessianProjector

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open CubicDifferential Module MvPolynomial
open HessianProjector (Hess)

variable {N : ℕ} {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)
abbrev third : Tensor (CoordinateSpace N) := hessianLinearMap F hF

theorem swap (x y : CoordinateSpace N) : third hF x y = third hF y x := by
  apply LinearMap.ext
  intro z
  change hessian F x y z = hessian F y x z
  unfold hessian
  simp_rw [eval_linear (second_derivative_homogeneous hF _ _) x 0,
    eval_linear (second_derivative_homogeneous hF _ _) y 0,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [pderiv_comm i j]
  ring

theorem cubic (hi : HasIsolatedGradientZero F) : Cubic (third hF) := by
  refine ⟨swap hF,hessianForm_symm F,?_⟩
  intro x hx
  by_contra hn
  obtain ⟨p,hp⟩ := hessian_basepoint_free hF hi x hn
  apply hp
  change third hF p x x = 0
  rw [swap hF,show third hF x p x = third hF x x p from hessianForm_symm F x _ _,hx]
  rfl

theorem matrix (x : CoordinateSpace N) :
    Hess F x = LinearMap.toMatrix (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N)).dualBasis
      (third hF x) := by
  ext i j
  rw [LinearMap.toMatrix_apply,Module.Basis.dualBasis_repr,
    Pi.basisFun_apply,Pi.basisFun_apply]
  change _ = hessianForm F x _ _
  rw [hessianForm_symm,HessianCompatibility.hessianForm_basis]
  rfl

theorem matrix_rank (x : CoordinateSpace N) : (Hess F x).rank = finrank ℂ (third hF x).range := by
  rw [matrix hF,Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ (Fin N)).dualBasis
    (Pi.basisFun ℂ (Fin N)),Matrix.toLin_toMatrix]

/-- A linear projective plane in the ambient Hessian rank locus.
No condition that the plane lie on the hypersurface is imposed. -/
def ContainsPlane (F : CubicPolynomial N) : Prop :=
  ∃ P : Submodule ℂ (CoordinateSpace N), finrank ℂ P = 3 ∧
    ∀ x ∈ P, x ≠ 0 → (Hess F x).rank ≤ 3

theorem plane_iff : ContainsPlane F ↔ ∃ P, Plane (third hF) P := by
  constructor
  · rintro ⟨P,hp,hr⟩
    refine ⟨P,hp,fun x hx => ?_⟩
    by_cases hz : x = 0
    · rw [hz,map_zero,LinearMap.range_zero,finrank_bot]
      decide
    · rw [← matrix_rank]
      exact hr x hx hz
  · rintro ⟨P,hp⟩
    refine ⟨P,hp.dim,fun x hx _ => ?_⟩
    rw [matrix_rank hF]
    exact hp.bound _ hx

end NcCubic.Paper.HessianPlane
