/- Joint injectivity of scalar evaluations on one tensor factor over ℂ.
The other algebra can have nilpotents, or have arbitrary dimension. -/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open scoped TensorProduct

variable {A R : Type*} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]

def specializeLeft (f : A →ₐ[ℂ] R) : A ⊗[ℂ] R →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift f (AlgHom.id ℂ R) (fun _ _ => Commute.all _ _)

@[simp] theorem specializeLeft_tmul (f : A →ₐ[ℂ] R) (a : A) (r : R) :
    specializeLeft f (a ⊗ₜ[ℂ] r) = f a * r :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem specializeLeft_left (f : A →ₐ[ℂ] R) :
    (specializeLeft f).comp Algebra.TensorProduct.includeLeft = f :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem specializeLeft_right (f : A →ₐ[ℂ] R) :
    (specializeLeft f).comp Algebra.TensorProduct.includeRight = AlgHom.id ℂ R := by
  ext r
  change specializeLeft f (1 ⊗ₜ[ℂ] r) = r
  rw [specializeLeft_tmul,map_one,one_mul]

theorem joint_injective {J : Type*} (x : J → A →ₐ[ℂ] ℂ)
    (hx : ∀ a, (∀ j, x j a = 0) → a = 0)
    (z : A ⊗[ℂ] R)
    (hz : ∀ j, specializeLeft ((Algebra.ofId ℂ R).comp (x j)) z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  apply e.injective
  rw [map_zero]
  ext i
  apply hx
  intro j
  suffices h : ∀ w : A ⊗[ℂ] R, x j (e w i) =
      b.repr (specializeLeft ((Algebra.ofId ℂ R).comp (x j)) w) i by
    rw [h,hz,map_zero,Finsupp.zero_apply]
  intro w
  induction w using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add,Finsupp.add_apply,ha,hc]
  | tmul a r =>
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul,
      specializeLeft_tmul, AlgHom.comp_apply]
    change b.repr r i * x j a = b.repr (algebraMap ℂ R (x j a) * r) i
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

end NcCubic.Paper.Fermat
