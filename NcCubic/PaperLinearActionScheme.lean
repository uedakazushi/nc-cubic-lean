/- Linear coordinate substitutions on the actual graded quotient and
the induced scheme morphisms of the hypersurface over Spec ℂ. -/
module
public import NcCubic.PaperLinearActionMatrices
public import StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open Stacks.HomogeneousIdeal (quotientMk quotientGrading mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ) (M : GLN (n+1) ℂ)
  (hM : Matrix.ProjGenLinGroup.mk M ∈ ProjectiveAut.group F)

include hM in
theorem pullback_le : F.coneIdeal.toIdeal ≤ F.coneIdeal.toIdeal.comap (transform M⁻¹).toRingHom := by
  obtain ⟨u,hu⟩ := (ProjectiveAut.mem_group F M).mp hM
  rw [substitution] at hu
  change Ideal.span {F.form} ≤ (Ideal.span {F.form}).comap _
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
  exact Ideal.mem_span_singleton.mpr ⟨C (u : ℂ),hu.trans (mul_comm _ _)⟩

def pullback : quotientGrading F.coneIdeal →+*ᵍ quotientGrading F.coneIdeal where
  toRingHom := Ideal.quotientMap F.coneIdeal.toIdeal (transform M⁻¹).toRingHom (pullback_le F M hM)
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading F.coneIdeal (transform_homogeneous hp M⁻¹)

theorem pullback_mk (p : Form (n+1) ℂ) :
    pullback F M hM (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (transform M⁻¹ p) := rfl

theorem pullback_surjective : Function.Surjective (pullback F M hM) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ (transform M p),?_⟩
  rw [pullback_mk,← AlgHom.comp_apply,← transform_mul,inv_mul_cancel,transform_one,AlgHom.id_apply]

def morphism : F.hypersurface ⟶ F.hypersurface :=
  Proj.map (pullback F M hM) (Proj.irrelevant_le_map_of_surjective _ (pullback_surjective F M hM))

theorem morphism_base : morphism F M hM ≫ structureMap F = structureMap F := by
  rw [structureMap,embedding,projToSpecCoeff,Proj.map_toSpecZero_assoc,← Spec.map_comp,
    morphism,Proj.map_toSpecZero_assoc,← Spec.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  let a := (DirectSum.decompose (polyGrading ℂ n) (C c)) 0
  have h : (a : Form (n+1) ℂ) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change pullback F M hM (Ideal.Quotient.mk _ (a : Form (n+1) ℂ)) =
    Ideal.Quotient.mk _ (a : Form (n+1) ℂ)
  rw [pullback_mk,h,transform_C]

theorem result_ne (M : GLN (n+1) ℂ) {x : Fin (n+1) → ℂ} (hx : x ≠ 0) :
    M.val.mulVec x ≠ 0 := by
  intro he
  have h := congrArg (M⁻¹).val.mulVec he
  rw [Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero] at h
  exact hx h

theorem morphism_point (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (ha : eval x F.form = 0) :
    embedding F.form F.homogeneous (morphism F M hM (point F x hx ha)) =
      ambientPoint (M.val.mulVec x) (result_ne M hx) := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d p hp
  have hd := (mem_homogeneousSubmodule d _).mp hp
  change pullback F M hM (Ideal.Quotient.mk F.coneIdeal.toIdeal p) ∈
    (point F x hx ha).asHomogeneousIdeal ↔ _
  rw [pullback_mk,mem_point _ _ _ _ (transform_homogeneous hd M⁻¹),
    mem_ambientPoint _ _ hd,← substitution,substitution_eval]

end NcCubic.Paper.LinearAction
