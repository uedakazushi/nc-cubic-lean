/- Coordinate-ring action of changes of frame. In particular these
give the actual descent isomorphisms of the affine closed subschemes. -/
module
public import NcCubic.PaperFamilyChange

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Change
open JacobiEquations MvPolynomial

variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def genericTensor (N : ℕ) (A : Type*) [CommRing A] : Exterior N (Parameters N A) :=
  parametersEquiv N A _ (AlgHom.id A _)

theorem generic_ordered : ordered (genericTensor N A) = universal N A :=
  (universal_specialize (AlgHom.id A (Parameters N A))).symm

theorem generic_eval [Algebra A B] (x : Parameters N A →ₐ[A] B) :
    tensorBase x.toRingHom (genericTensor N A) = parametersEquiv N A B x :=
  (parameters_comp x (AlgHom.id A _)).symm

variable (g h : Change N A)

def pull : Parameters N A →ₐ[A] Parameters N A :=
  (parametersEquiv N A _).symm (tensor (base C g) (genericTensor N A))

theorem pull_eval [Algebra A B] (x : Parameters N A →ₐ[A] B) :
    parametersEquiv N A B (x.comp (pull g)) =
      tensor (base (algebraMap A B) g) (parametersEquiv N A B x) := by
  have he : x.toRingHom.comp C = algebraMap A B := RingHom.ext fun a => x.commutes a
  rw [parameters_comp,pull,Equiv.apply_symm_apply,← tensor_base,generic_eval,base_comp,he]

theorem pull_ordered : specialize (pull g).toRingHom (universal N A) =
    ordered (tensor (base C g) (genericTensor N A)) := by
  rw [universal_specialize,pull,Equiv.apply_symm_apply]

theorem pull_one : pull (1 : Change N A) = AlgHom.id A _ := by
  apply (parametersEquiv N A _).injective
  rw [pull,Equiv.apply_symm_apply,map_one,tensor_one]
  rfl

theorem pull_mul : pull (g*h) = (pull h).comp (pull g) := by
  apply (parametersEquiv N A _).injective
  rw [pull_eval,pull,pull,Equiv.apply_symm_apply,Equiv.apply_symm_apply,map_mul,tensor_mul]
  rfl

theorem pull_center (u : Aˣ) : pull (center N u) = AlgHom.id A _ := by
  have ht : base (C : A →+* Parameters N A) (center N u) =
      center N (Units.map (C : A →+* Parameters N A).toMonoidHom u) := by
    ext i j
    · by_cases h : i = j <;> simp [base,center,scalar,Matrix.GeneralLinearGroup.coe_scalar,h,
        Matrix.scalar_apply]
    · simp [base,center]
  apply (parametersEquiv N A _).injective
  rw [pull,Equiv.apply_symm_apply,ht,center_tensor]
  rfl

def transition : Parameters N A ≃ₐ[A] Parameters N A :=
  AlgEquiv.ofAlgHom (pull g) (pull g⁻¹)
    (by rw [← pull_mul,inv_mul_cancel,pull_one])
    (by rw [← pull_mul,mul_inv_cancel,pull_one])

theorem transition_ideal (F : Form N A) :
    universalIdeal F = (universalIdeal (cubic g F)).map (transition g).toRingEquiv.toRingHom := by
  change universalIdeal F = (universalIdeal (cubic g F)).map (pull g).toRingHom
  have he : (pull g).toRingHom.comp C = C := RingHom.ext fun a => (pull g).commutes a
  rw [universalIdeal,universalIdeal,← equationsIdeal_map,pull_ordered,map_map,he,
    ← cubic_base,ideal_eq,generic_ordered]

def descend (F : Form N A) : ChartAlgebra (cubic g F) ≃ₐ[A] ChartAlgebra F :=
  Ideal.quotientEquivAlg _ _ (transition g) (transition_ideal g F)

theorem descend_mk (F : Form N A) (p : Parameters N A) :
    descend g F (quotient _ p) = quotient F (pull g p) := rfl

end NcCubic.Paper.Family.Change
