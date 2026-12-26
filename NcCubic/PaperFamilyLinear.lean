/- The representation is linear, with pointwise scalar multiplication
on the actual biderivations. -/
module
public import NcCubic.PaperFamilyRepresentation
public import NcCubic.PaperFamilyLine
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
open scoped TensorProduct
variable {N : ℕ} {A : Type*} [CommRing A]

abbrev Operations (F : Equation N A) := ∀ i, F.Chart i → F.Chart i → F.Chart i

def Bivector.values {F : Equation N A} (B : Bivector F) : Operations F := fun i => (B.bracket i).op

theorem Bivector.values_injective {F : Equation N A} :
    Function.Injective (Bivector.values (F := F)) := by
  intro B D h
  exact Bivector.ext fun i a b => congrFun (congrFun (congrFun h i) (F.chart i (X a)))
    (F.chart i (X b))

namespace Equation
variable (F : Equation N A)

theorem contract_add (P Q : Exterior N A) (i j : Fin N) :
    F.contract (P + Q) i j = F.contract P i j + F.contract Q i j := by
  simp only [contract,contraction,ordered,map_add,add_mul,Finset.sum_add_distrib]

theorem contract_smul (c : A) (P : Exterior N A) (i j : Fin N) :
    F.contract (c • P) i j = C c * F.contract P i j := by
  simp only [contract,contraction,ordered_smul,map_mul,mul_assoc,Finset.mul_sum]

theorem output_add (P Q : Exterior N A) (i j k : Fin N) :
    F.output (P + Q) i j k = F.output P i j k + F.output Q i j k := by
  simp only [output,eulerWedge2,F.contract_add]
  ring

theorem output_smul (c : A) (P : Exterior N A) (i j k : Fin N) :
    F.output (c • P) i j k = C c * F.output P i j k := by
  simp only [output,eulerWedge2,F.contract_smul]
  ring

variable [Algebra ℂ A]

theorem values_formula (P : Exterior N A) (i : Fin N) (p q : Form N A) :
    (F.bivector P).values i (F.chart i p) (F.chart i q) =
      pairing (F.chart i) (fun a b => F.chart i (F.output P i a b)) p q := by
  simp only [Bivector.values,Biderivation.formula,(F.encodes_bivector P).entry]

def valueMap : Exterior N A →ₗ[A] Operations F where
  toFun P := (F.bivector P).values
  map_add' P Q := by
    funext i x y
    obtain ⟨p,rfl⟩ := F.chart_surjective i x
    obtain ⟨q,rfl⟩ := F.chart_surjective i y
    simp only [Pi.add_apply,F.values_formula,pairing,direction,F.output_add,map_add,add_mul,
      Finset.sum_add_distrib]
  map_smul' c P := by
    funext i x y
    obtain ⟨p,rfl⟩ := F.chart_surjective i x
    obtain ⟨q,rfl⟩ := F.chart_surjective i y
    simp only [RingHom.id_apply,Pi.smul_apply,F.values_formula,pairing,direction,F.output_smul,
      map_mul,mul_assoc,← Finset.mul_sum]
    exact (Algebra.smul_def c (_ : F.Chart i)).symm

/-- The submodule of all global sections in the product of the
chartwise operation spaces. -/
def sections (hN : 5 ≤ N) : Submodule A (Operations F) where
  carrier := Set.range Bivector.values
  zero_mem' := ⟨F.bivector 0,F.valueMap.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨B,rfl⟩ ⟨D,rfl⟩
    obtain ⟨P,rfl⟩ := (F.bivector_bijective hN).2 B
    obtain ⟨Q,rfl⟩ := (F.bivector_bijective hN).2 D
    exact ⟨F.bivector (P+Q),F.valueMap.map_add P Q⟩
  smul_mem' := by
    rintro c _ ⟨B,rfl⟩
    obtain ⟨P,rfl⟩ := (F.bivector_bijective hN).2 B
    exact ⟨F.bivector (c • P),F.valueMap.map_smul c P⟩

def sectionEquiv (hN : 5 ≤ N) : Exterior N A ≃ₗ[A] F.sections hN :=
  LinearEquiv.ofBijective (F.valueMap.codRestrict (F.sections hN) (fun P => ⟨F.bivector P,rfl⟩))
    ⟨fun _ _ h => (F.bivector_bijective hN).1 (Bivector.values_injective
      (congrArg Subtype.val h)),by
      rintro ⟨_,B,rfl⟩
      obtain ⟨P,rfl⟩ := (F.bivector_bijective hN).2 B
      exact ⟨P,rfl⟩⟩

def bundleEquiv (hN : 5 ≤ N) : F.Bundle ≃ₗ[A] F.sections hN :=
  (F.frame (by omega)).symm.trans (F.sectionEquiv hN)

theorem bundleEquiv_apply (hN : 5 ≤ N) (P : Exterior N A) :
    (F.bundleEquiv hN (P ⊗ₜ[A] F.generator)).val = (F.bivector P).values := by
  rw [← F.frame_apply (by omega),bundleEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

end Equation
end NcCubic.Paper.Family
