/- The affine tensor equations cut out a global closed subscheme of
the total space of the twisted exterior cube. -/
module
public import NcCubic.PaperFamilyIncidenceProj
public import NcCubic.PaperFamilyMatrixBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Incidence
open MvPolynomial JacobiEquations AlgebraicGeometry CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ} (J : Ideal (MatrixRing N))

theorem ideal_le : (ideal (N := N) ⊥).toIdeal ≤ (ideal J).toIdeal := by
  rw [ideal_eq,ideal_eq,Ideal.map_bot,sup_bot_eq]
  exact le_sup_left

def factor : quotientGrading (ideal (N := N) ⊥) →+*ᵍ quotientGrading (ideal J) where
  toRingHom := Ideal.Quotient.factor (ideal_le J)
  map_mem := by
    intro n x hx
    obtain ⟨p,hp,rfl⟩ := (Stacks.HomogeneousIdeal.mem_quotientGrading_iff _ _).mp hx
    exact Stacks.HomogeneousIdeal.mk_mem_quotientGrading _ hp

theorem factor_surjective : Function.Surjective (factor J) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ p,rfl⟩

def includeSpace : space J ⟶ space (N := N) ⊥ :=
  Proj.map (factor J) (Proj.irrelevant_le_map_of_surjective _ (factor_surjective J))

instance includeSpace_closed : IsClosedImmersion (includeSpace J) :=
  Proj.isClosedImmersion_map_of_surjective _ (factor_surjective J)

theorem includeSpace_project : includeSpace J ≫ project ⊥ = project J := by
  rw [includeSpace,project,← Proj.map_comp]
  have he : (factor J).comp (parameters (N := N) ⊥) = parameters J := by
    ext
    rfl
  simp only [he,project]

def includeSmooth := includeSpace J ∣_ (project ⊥ ⁻¹ᵁ smoothProjective N)

instance includeSmooth_closed : IsClosedImmersion (includeSmooth J) := by
  unfold includeSmooth
  infer_instance

end NcCubic.Paper.Family.Incidence
