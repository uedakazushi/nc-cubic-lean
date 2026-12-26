/- Every first-order point of the fixed scheme over the sum determines
a unique direction, and a direction lifts precisely when it belongs to L. -/
module

public import NcCubic.PaperNonellipticComponent

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial

variable (ε : Kind)

def coordinatesOf {A : Type*} [CommRing A] [Algebra ℂ A] (φ : Fixed ε →ₐ[ℂ] A) :
    Param →ₐ[ℂ] A := φ.comp (Ideal.Quotient.mkₐ ℂ (poissonIdeal ε))

theorem coordinatesOf_kernel {A : Type*} [CommRing A] [Algebra ℂ A] (φ : Fixed ε →ₐ[ℂ] A) :
    poissonIdeal ε ≤ RingHom.ker (coordinatesOf ε φ).toRingHom :=
  (JacobiEquations.quotientEquiv (poissonIdeal ε) φ).property

theorem coordinatesOf_injective {A : Type*} [CommRing A] [Algebra ℂ A] :
    Function.Injective (coordinatesOf ε (A := A)) := by
  intro φ ψ h
  exact Ideal.Quotient.algHom_ext ℂ h

theorem tangent_all (φ : Fixed ε →ₐ[ℂ] Dual) (hφ : ∀ p, (φ p).fst = atSum ε p) :
    ∃! v, tensor v ∈ L ∧ coordinatesOf ε φ = atJet v := by
  have h (p : Param) : (coordinatesOf ε φ p).fst = atPoint v₀ p :=
    hφ (Ideal.Quotient.mk (poissonIdeal ε) p)
  obtain ⟨v,hv,hu⟩ := atJet_surjective _ h
  refine ⟨v,⟨?_,hv.symm⟩,fun w hw => hu w hw.2.symm⟩
  rw [← tangent_tensor ε, hv]
  exact coordinatesOf_kernel ε φ

theorem tangent_iff (v : Col → ℂ) :
    (∃! φ : Fixed ε →ₐ[ℂ] Dual, (∀ p, (φ p).fst = atSum ε p) ∧
      coordinatesOf ε φ = atJet v) ↔ tensor v ∈ L := by
  rw [← tangent_tensor ε]
  constructor
  · rintro ⟨φ,⟨_,h⟩,_⟩
    rw [← h]
    exact coordinatesOf_kernel ε φ
  · intro h
    let E := JacobiEquations.quotientEquiv (B := Dual) (poissonIdeal ε)
    let φ := E.symm ⟨atJet v,h⟩
    have hv : coordinatesOf ε φ = atJet v := congrArg Subtype.val (E.apply_symm_apply _)
    refine ⟨φ,⟨?_,hv⟩, fun ψ hψ => coordinatesOf_injective ε (hψ.2.trans hv.symm)⟩
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change (coordinatesOf ε φ p).fst = atPoint v₀ p
    rw [hv, atJet_fst]

end NcCubic.Paper.Nonelliptic
