/- Actual scheme automorphisms and their inverses. The two composites
are checked on the entire graded coordinate ring. -/
module
public import NcCubic.PaperLinearActionScheme
public import NcCubic.PaperFixedAction

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family ProjectiveAut
open Stacks.HomogeneousIdeal (quotientGrading)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) {M K : GLN (n+1) ℂ}
    (hM : Matrix.ProjGenLinGroup.mk M ∈ group F) (hK : Matrix.ProjGenLinGroup.mk K ∈ group F)

theorem morphism_cancel (he : M*K = 1) :
    morphism F K hK ≫ morphism F M hM = 𝟙 F.hypersurface := by
  have h : (pullback F K hK).comp (pullback F M hM) =
      GradedRingHom.id (quotientGrading F.coneIdeal) := by
    apply GradedRingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [GradedRingHom.comp_apply,pullback_mk,pullback_mk,← AlgHom.comp_apply,
      ← transform_mul,← mul_inv_rev,he,inv_one,transform_one,AlgHom.id_apply,
      GradedRingHom.id_apply]
  rw [morphism,morphism,← Proj.map_comp]
  simp only [h,Proj.map_id]

include hM in
theorem inv_mem : Matrix.ProjGenLinGroup.mk M⁻¹ ∈ group F := by
  rw [map_inv]
  exact (group F).inv_mem hM

def iso : F.hypersurface ≅ F.hypersurface where
  hom := morphism F M hM
  inv := morphism F M⁻¹ (inv_mem F hM)
  hom_inv_id := morphism_cancel F (inv_mem F hM) hM (inv_mul_cancel _)
  inv_hom_id := morphism_cancel F hM (inv_mem F hM) (mul_inv_cancel _)

def automorphism : Aut (over F) :=
  .of (Over.isoMk (iso F hM) (morphism_base F M hM))

theorem automorphism_represents : Represents F (automorphism F hM) M.val := by
  intro x hx he
  exact ⟨result_ne M hx,morphism_point F M hM x hx he⟩

theorem lift_in_group (p : group F) :
    Matrix.ProjGenLinGroup.mk (lift F p).1 ∈ group F :=
  (project_lift F p).symm ▸ p.property

def act (p : group F) : Aut (over F) := automorphism F (lift_in_group F p)

theorem act_represents (p : group F) : Represents F (act F p) (lift F p).1.val :=
  automorphism_represents F (lift_in_group F p)

end NcCubic.Paper.LinearAction
