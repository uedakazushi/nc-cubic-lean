/- Coordinate changes between two possibly different cubic hypersurfaces.
This extends the construction of PaperAutAction to arrows of the
relative presentation over an arbitrary coefficient ring. -/
module
public import NcCubic.PaperAutAction

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.LinearChange
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open Stacks.HomogeneousIdeal (quotientGrading mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open CanonicalHypersurface (embedding)
open SchemeAut (over projection)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {A : Type} [CommRing A] (F G H : Equation (n+1) A)
    (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

include hg in
theorem inverse : Change.cubic g⁻¹ G.form = F.form := by
  rw [← hg,← Change.cubic_mul,inv_mul_cancel,Change.cubic_one]

include hg in
theorem pullback_le :
    G.coneIdeal.toIdeal ≤ F.coneIdeal.toIdeal.comap (transform g.1⁻¹).toRingHom := by
  change Ideal.span {G.form} ≤ (Ideal.span {F.form}).comap _
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,← hg]
  refine Ideal.mem_span_singleton.mpr ⟨C (g.2 : A),?_⟩
  rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Change.cubic,map_mul,transform_C,
    ← AlgHom.comp_apply,← transform_mul,inv_mul_cancel,transform_one,AlgHom.id_apply,mul_comm]

def pull : quotientGrading G.coneIdeal →+*ᵍ quotientGrading F.coneIdeal where
  toRingHom := Ideal.quotientMap F.coneIdeal.toIdeal (transform g.1⁻¹).toRingHom
    (pullback_le F G g hg)
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading F.coneIdeal (transform_homogeneous hp _)

theorem pull_mk (p : Form (n+1) A) :
    pull F G g hg (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (transform g.1⁻¹ p) := rfl

theorem pull_surjective : Function.Surjective (pull F G g hg) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ (transform g.1 p),?_⟩
  rw [pull_mk,← AlgHom.comp_apply,← transform_mul,inv_mul_cancel,transform_one,AlgHom.id_apply]

def map : F.hypersurface ⟶ G.hypersurface :=
  Proj.map (pull F G g hg) (Proj.irrelevant_le_map_of_surjective _ (pull_surjective F G g hg))

theorem map_base : map F G g hg ≫ projection G = projection F := by
  rw [projection,projection,embedding,embedding,projToSpecCoeff,Proj.map_toSpecZero_assoc,
    Proj.map_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp,map,Proj.map_toSpecZero_assoc,
    ← Spec.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  let a := (DirectSum.decompose (polyGrading A n) (C c)) 0
  have h : (a : Form (n+1) A) = C c := DirectSum.decompose_of_mem_same _
    ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))
  change pull F G g hg (Ideal.Quotient.mk _ (a : Form (n+1) A)) =
    Ideal.Quotient.mk _ (a : Form (n+1) A)
  rw [pull_mk,h,transform_C]

theorem map_mul (k : Change (n+1) A) (hk : Change.cubic k G.form = H.form)
    (h : Change.cubic (k*g) F.form = H.form) :
    map F H (k*g) h = map F G g hg ≫ map G H k hk := by
  rw [map,map,map,← Proj.map_comp]
  apply Proj.map_congr
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply,pull_mk,pull_mk,pull_mk,Prod.fst_mul,mul_inv_rev,
    transform_mul,AlgHom.comp_apply]

theorem map_one (h : Change.cubic 1 F.form = F.form) :
    map F F 1 h = 𝟙 _ := by
  refine (Proj.map_congr ?_ _ _).trans Proj.map_id
  apply GradedRingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [pull_mk,Prod.fst_one,inv_one,transform_one,AlgHom.id_apply,GradedRingHom.id_apply]

theorem map_cancel (k : Change (n+1) A) (hk : Change.cubic k G.form = F.form)
    (e : k*g = 1) : map F G g hg ≫ map G F k hk = 𝟙 _ := by
  have h : Change.cubic (k*g) F.form = F.form := by rw [e,Change.cubic_one]
  rw [← map_mul F G F g hg k hk h]
  revert h
  rw [e]
  exact map_one F

def iso : F.hypersurface ≅ G.hypersurface where
  hom := map F G g hg
  inv := map G F g⁻¹ (inverse F G g hg)
  hom_inv_id := map_cancel F G g hg g⁻¹ (inverse F G g hg) (inv_mul_cancel _)
  inv_hom_id := map_cancel G F g⁻¹ (inverse F G g hg) g hg (mul_inv_cancel _)

def overIso : over F ≅ over G := Over.isoMk (iso F G g hg) (map_base F G g hg)

theorem map_fixed (h : Change.cubic g F.form = F.form)
    (hm : Matrix.ProjGenLinGroup.mk g.1 ∈ ProjectiveAut.group F) :
    map F F g h = SchemeAut.morphism F g.1 hm := rfl

end NcCubic.Paper.RelativePGL.LinearChange
