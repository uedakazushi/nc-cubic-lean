/- Strengthening of the affine-base representation to a tensor-product
isomorphism on global sections. The map is geometric on every chart. -/
module
public import NcCubic.PaperFamilyNaturality
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open Geometry.KoszulCoordinates JacobiEquations
open scoped TensorProduct
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

def exteriorBase : B ⊗[A] Exterior N A ≃ₗ[B] Exterior N B :=
  ((basis N A).baseChange B).equivFun.trans (basis N B).equivFun.symm

theorem exteriorBase_apply (P : Exterior N A) :
    exteriorBase ((1 : B) ⊗ₜ[A] P) = tensorBase (algebraMap A B) P := by
  rw [exteriorBase,tensorBase,LinearEquiv.trans_apply]
  apply congrArg (basis N B).equivFun.symm
  funext i
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def,mul_one]

namespace Equation
variable [Algebra ℂ A] [Algebra ℂ B] (F : Equation N A) (hN : 5 ≤ N)

def sectionBase :
    B ⊗[A] F.sections hN ≃ₗ[B] (F.base (algebraMap A B)).sections hN :=
  (LinearEquiv.baseChange A B _ _ (F.sectionEquiv hN).symm).trans
    (exteriorBase.trans ((F.base (algebraMap A B)).sectionEquiv hN))

theorem sectionBase_apply (P : Exterior N A) :
    F.sectionBase hN ((1 : B) ⊗ₜ[A] F.sectionEquiv hN P) =
      (F.base (algebraMap A B)).sectionEquiv hN (tensorBase (algebraMap A B) P) := by
  rw [sectionBase,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,exteriorBase_apply]

theorem sectionBase_values (s : F.sections hN) (i : Fin N) (x y : F.Chart i) :
    F.baseChart (algebraMap A B) i (s.val i x y) =
      (F.sectionBase hN ((1 : B) ⊗ₜ[A] s)).val i (F.baseChart (algebraMap A B) i x)
        (F.baseChart (algebraMap A B) i y) := by
  obtain ⟨P,rfl⟩ := (F.sectionEquiv hN).surjective s
  rw [sectionBase_apply]
  exact F.values_base (algebraMap A B) P i x y

end Equation
end NcCubic.Paper.Family
