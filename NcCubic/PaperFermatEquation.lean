/- The Fermat Hessian is diagonal. In a Poisson block basis the mixed
Hessian entries vanish, forcing disjoint coordinate supports. -/
module
public import NcCubic.PaperFermatParametrization
public import NcCubic.AffineClassification
public import NcCubic.PaperNonellipticJacobiIdeal
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial CubicDifferential
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ}

def cubic (N : ℕ) : CubicPolynomial N := ∑ i, X i ^ 3

theorem homogeneous (N : ℕ) : (cubic N).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => (isHomogeneous_X _ _).pow 3)

theorem derivative (i : Fin N) : pderiv i (cubic N) = 3 * X i ^ 2 := by
  simp [cubic,pderiv_X,Pi.single_apply,mul_ite]

theorem isolated (N : ℕ) : HasIsolatedGradientZero (cubic N) := by
  intro v hv
  funext i
  have hi := hv i
  norm_num [derivative] at hi
  exact hi

theorem cubic_ne (hn : 0 < N) : cubic N ≠ 0 := by
  intro h
  let i : Fin N := ⟨0,hn⟩
  have he := isolated N (Pi.single i 1) (fun j => by rw [h,map_zero,map_zero])
  have hz := congrFun he i
  simp at hz

theorem hessian_apply (p v w : CoordinateSpace N) :
    hessian (cubic N) p v w = ∑ i, v i * w i * (6*p i) := by
  unfold hessian
  apply Finset.sum_congr rfl
  intro i _
  have h3 : pderiv i (3 : CubicPolynomial N) = 0 := by
    rw [← map_ofNat (C : ℂ →+* CubicPolynomial N), pderiv_C]
  rw [Finset.sum_eq_single i]
  · simp [derivative,h3]
    left
    ring
  · intro j _ hj
    simp [derivative,h3,pderiv_X,hj]
  · simp

theorem hessian_single (i : Fin N) (v w : CoordinateSpace N) :
    hessianForm (cubic N) (Pi.single i 1) v w = v i * w i * 6 := by
  change hessian _ _ _ _ = _
  rw [hessian_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

abbrev Poisson (P : Trivector N) :=
  SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients (cubic N) P))

def poissonIdeal (N : ℕ) : Ideal (Param N) := JacobiEquations.universalIdeal (cubic N)
abbrev Fixed (N : ℕ) := Param N ⧸ poissonIdeal N

theorem point_iff (x : Param N →ₐ[ℂ] ℂ) :
    poissonIdeal N ≤ RingHom.ker x.toRingHom ↔ Poisson (JacobiRestriction.parameter x) := by
  have h := JacobiEquations.universalIdeal_complex_iff (cubic N)
    (JacobiEquations.parametersEquiv N ℂ ℂ x)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem disjoint_support {P : Trivector N} (hJ : Poisson P) {k m : ℕ}
    {b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)}
    (hb : HasBlockTrivector P b)
    {s t : Fin k} (hst : s ≠ t) (a c : Fin 3) (i : Fin N) :
    b (.inl (s,a)) i * b (.inl (t,c)) i = 0 := by
  have hH := (CubicJacobi.jacobi_iff_hessians_compatible _ _ (homogeneous N) (isolated N)).mp hJ
  have h := BlockHessian.compatible_cross_zero P b hb _ (hH (Pi.single i 1)) s t hst a c
  rw [hessian_single] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

end NcCubic.Paper.Fermat
