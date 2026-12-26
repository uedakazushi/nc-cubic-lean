/- Restriction of projective linear transformations, functorially in
the coefficient ring. The center acts trivially on all functions of the
scheme, by the cancellation of equal powers of a unit. -/
module
public import NcCubic.PaperAutRatios
public import NcCubic.PaperAutTransport
public import NcCubic.PaperLinearAction

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open ProjectiveAut (group lift project_lift)
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open Stacks.HomogeneousIdeal (quotientMk quotientGrading mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {A : Type} [CommRing A] (F : Equation (n+1) A)
section
variable (M : GLN (n+1) A)
  (hM : Matrix.ProjGenLinGroup.mk M ∈ ProjectiveAut.group F)

include hM in
theorem pullback_le : F.coneIdeal.toIdeal ≤ F.coneIdeal.toIdeal.comap (transform M⁻¹).toRingHom := by
  obtain ⟨u,hu⟩ := (ProjectiveAut.mem_group F M).mp hM
  rw [show aeval (linearForm M.val) = transform M⁻¹ by rw [transform,inv_inv]] at hu
  change Ideal.span {F.form} ≤ (Ideal.span {F.form}).comap _
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
  exact Ideal.mem_span_singleton.mpr ⟨C (u : A),hu.trans (mul_comm _ _)⟩

def pullback : quotientGrading F.coneIdeal →+*ᵍ quotientGrading F.coneIdeal where
  toRingHom := Ideal.quotientMap F.coneIdeal.toIdeal (transform M⁻¹).toRingHom (pullback_le F M hM)
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading F.coneIdeal (transform_homogeneous hp M⁻¹)

theorem pullback_mk (p : Form (n+1) A) :
    pullback F M hM (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (transform M⁻¹ p) := rfl

theorem pullback_surjective : Function.Surjective (pullback F M hM) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ (transform M p),?_⟩
  rw [pullback_mk,← AlgHom.comp_apply,← transform_mul,inv_mul_cancel,transform_one,AlgHom.id_apply]

def morphism : F.hypersurface ⟶ F.hypersurface :=
  Proj.map (pullback F M hM) (Proj.irrelevant_le_map_of_surjective _ (pullback_surjective F M hM))

theorem morphism_base : morphism F M hM ≫ projection F = projection F := by
  rw [projection,embedding,projToSpecCoeff,Proj.map_toSpecZero_assoc,← Spec.map_comp,
    morphism,Proj.map_toSpecZero_assoc,← Spec.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  let a := (DirectSum.decompose (polyGrading A n) (C c)) 0
  have h : (a : Form (n+1) A) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change pullback F M hM (Ideal.Quotient.mk _ (a : Form (n+1) A)) =
    Ideal.Quotient.mk _ (a : Form (n+1) A)
  rw [pullback_mk,h,transform_C]

end
section
variable {M K : GLN (n+1) A}
    (hM : Matrix.ProjGenLinGroup.mk M ∈ group F) (hK : Matrix.ProjGenLinGroup.mk K ∈ group F)

theorem morphism_mul (h : Matrix.ProjGenLinGroup.mk (M*K) ∈ group F) :
    morphism F (M*K) h = morphism F K hK ≫ morphism F M hM := by
  rw [morphism,morphism,morphism,← Proj.map_comp]
  apply Proj.map_congr
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply,pullback_mk,pullback_mk,pullback_mk,mul_inv_rev,transform_mul,
    AlgHom.comp_apply]

theorem morphism_one (h : Matrix.ProjGenLinGroup.mk (1 : GLN (n+1) A) ∈ group F) :
    morphism F 1 h = 𝟙 _ := by
  refine (Proj.map_congr ?_ _ _).trans Proj.map_id
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [pullback_mk,inv_one,transform_one,AlgHom.id_apply,GradedRingHom.id_apply]

theorem morphism_scalar (u : Aˣ) (h : Matrix.ProjGenLinGroup.mk (scalar (n+1) u) ∈ group F) :
    morphism F (scalar (n+1) u) h = 𝟙 _ := by
  let z := Units.map ((Ideal.Quotient.mk F.coneIdeal.toIdeal).comp C).toMonoidHom u
  have he : ∀ d x, x ∈ quotientGrading F.coneIdeal d →
      pullback F (scalar (n+1) u) h x = (z : Form (n+1) A ⧸ F.coneIdeal.toIdeal)^d * x := by
    intro d x hx
    obtain ⟨p,hp,rfl⟩ := hx
    change pullback F (scalar (n+1) u) h (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (C (u : A)) ^ d * Ideal.Quotient.mk _ p
    rw [pullback_mk,← map_inv,transform_scalar u⁻¹ (show p.IsHomogeneous d from hp),inv_inv,
      map_mul,map_pow,map_pow]
  apply (cover F).openCover.hom_ext
  intro i
  change chartι F i ≫ morphism F _ _ = chartι F i ≫ 𝟙 _
  rw [Category.comp_id,chartι,Category.assoc,morphism,awayι_scalar _ z _ _ he]

theorem morphism_eq (he : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk K) :
    morphism F M hM = morphism F K hK := by
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  subst K
  have hs : Matrix.ProjGenLinGroup.mk (scalar (n+1) u) ∈ group F := by
    rw [Matrix.ProjGenLinGroup.mk_scalar]
    exact (group F).one_mem
  rw [morphism_mul F hM hs,morphism_scalar,Category.id_comp]

theorem morphism_cancel (he : M*K = 1) :
    morphism F K hK ≫ morphism F M hM = 𝟙 F.hypersurface := by
  have h : Matrix.ProjGenLinGroup.mk (M*K) ∈ group F := by
    rw [map_mul]
    exact (group F).mul_mem hM hK
  rw [← morphism_mul F hM hK h]
  revert h
  rw [he]
  exact morphism_one F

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

theorem lift_in_group (p : group F) :
    Matrix.ProjGenLinGroup.mk (lift F p).1 ∈ group F :=
  (project_lift F p).symm ▸ p.property

def act (p : group F) : Aut (over F) := automorphism F (lift_in_group F p)

theorem arrow_act (p : group F) (he : Matrix.ProjGenLinGroup.mk M = p.val) :
    arrow F (act F p) = morphism F M hM :=
  morphism_eq F (lift_in_group F p) hM ((project_lift F p).trans he.symm)

def action : group F →* Aut (over F) where
  toFun := act F
  map_one' := by
    apply arrow_injective F
    have h : Matrix.ProjGenLinGroup.mk (1 : GLN (n+1) A) ∈ group F := by
      rw [map_one]; exact (group F).one_mem
    rw [arrow_act F h 1 (map_one _),morphism_one,arrow_one]
  map_mul' p q := by
    apply arrow_injective F
    let M := (lift F p).1
    let K := (lift F q).1
    have he : Matrix.ProjGenLinGroup.mk (M*K) = (p*q).val :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (project_lift F p) (project_lift F q))
    rw [arrow_act F (he.symm ▸ (p*q).property) (p*q) he,arrow_mul,
      morphism_mul F (lift_in_group F p) (lift_in_group F q)]
    rfl

end

theorem action_eq (p : group F) :
    arrow F (action F p) = morphism F (lift F p).1 (lift_in_group F p) := rfl

theorem action_complex (F : Equation (n+1) ℂ) (hN : 3 ≤ n+1) :
    action F = LinearAction.action F hN := by
  apply MonoidHom.ext
  intro p
  rfl

variable {B : Type} [CommRing B] (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)

def groupChange : group F →* group G :=
  (show G = F.base e from Equation.ext h).symm ▸ ProjectiveAut.groupMap F e

theorem groupChange_val (p : group F) :
    (groupChange F G e h p).val = Matrix.ProjGenLinGroup.map e p.val := by
  have he : G = F.base e := Equation.ext h
  subst G
  rfl

theorem action_change (p : group F) :
    change F G e h (action F p) = action G (groupChange F G e h p) := by
  let q := groupChange F G e h p
  let K := Matrix.GeneralLinearGroup.map e (lift F p).1
  have he : Matrix.ProjGenLinGroup.mk K = q.val := by
    rw [groupChange_val,← project_lift F p]
    rfl
  apply transport_ext F G e h
  rw [change_transport,action_eq]
  change _ = arrow G (act G q) ≫ _
  rw [arrow_act G (he.symm ▸ q.property) q he,morphism,morphism,transport,
    ← Proj.map_comp,← Proj.map_comp]
  apply Proj.map_congr
  apply GradedRingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply,GradedRingHom.comp_apply,pullback_mk,coefficient_mk,
    coefficient_mk,pullback_mk,← transform_base,map_inv]

end NcCubic.Paper.SchemeAut
