/- At a specified cubic the isotropy group scheme of the
projective atlas is the fixed automorphism group scheme, via the
literal projection to its underlying projective transformation. -/
module
public import NcCubic.PolarRelativePointCoord

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] autGrp ptGrp

namespace Projective
open Geometric
open ProjectiveAut (Poisson)
variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 0 < n+1)
    (c : pt ⟶ Cubics (n+1)) (hc : c = point F hN ≫ baseMap hN) {D : Over Base}

include hc in
theorem isotropy_lift (z : D ⟶ atBase (projectiveAction hN) c) :
    ∃ k : D ⟶ AutScheme F, k ≫ embedding F = readCoord (projectiveAction hN) c D z := by
  subst c
  exact (Projective.fixes F hN _ (toPoint D)).mp (read_mem _ _ z)

include hc in
theorem isotropy_section :
    ∃ z : AutScheme F ⟶ atBase (projectiveAction hN) c,
      readCoord (projectiveAction hN) c _ z = embedding F := by
  subst c
  apply read_surj
  exact (Projective.fixes F hN _ (toPoint _)).mpr ⟨𝟙 _,Category.id_comp _⟩

def asAut : atBase (projectiveAction hN) c ⟶ AutScheme F :=
  (isotropy_lift F hN c hc (𝟙 _)).choose

theorem asAut_coord (z : D ⟶ atBase (projectiveAction hN) c) :
    (z ≫ asAut F hN c hc) ≫ embedding F = readCoord (projectiveAction hN) c D z := by
  rw [Category.assoc,asAut,(isotropy_lift F hN c hc (𝟙 _)).choose_spec,← read_natural,
    Category.comp_id]

def isotropyIso : atBase (projectiveAction hN) c ≅ AutScheme F where
  hom := asAut F hN c hc
  inv := (isotropy_section F hN c hc).choose
  hom_inv_id := by
    apply read_inj
    rw [read_natural,(isotropy_section F hN c hc).choose_spec]
    exact (isotropy_lift F hN c hc (𝟙 _)).choose_spec
  inv_hom_id := by
    have := embedding_mono F
    apply (cancel_mono (embedding F)).mp
    rw [asAut_coord,(isotropy_section F hN c hc).choose_spec,Category.id_comp]

theorem embedding_mul (x y : D ⟶ AutScheme F) :
    (x*y) ≫ embedding F = (x ≫ embedding F) * (y ≫ embedding F) := by
  simp only [embedding,← Category.assoc,stabilizer_mul,project_mul]

theorem embedding_one (D : Over Base) : (1 : D ⟶ AutScheme F) ≫ embedding F = 1 := by
  rw [embedding,← Category.assoc,stabilizer_one]
  exact (projectGroup (n+1) D).map_one

theorem asAut_one (D : Over Base) :
    (1 : D ⟶ atBase (projectiveAction hN) c) ≫ asAut F hN c hc = 1 := by
  have := embedding_mono F
  apply (cancel_mono (embedding F)).mp
  rw [asAut_coord,map_one,embedding_one]

theorem asAut_mul (x y : D ⟶ atBase (projectiveAction hN) c) :
    (x*y) ≫ asAut F hN c hc = (x ≫ asAut F hN c hc) * (y ≫ asAut F hN c hc) := by
  have := embedding_mono F
  apply (cancel_mono (embedding F)).mp
  rw [asAut_coord,map_mul,embedding_mul,asAut_coord,asAut_coord]

instance isotropyIso_monHom : IsMonHom (isotropyIso F hN c hc).hom where
  one_hom := by
    have e := asAut_one F hN c hc (𝟙_ (Over Base))
    rw [Hom.one_def,Hom.one_def,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp,
      Category.id_comp] at e
    exact e
  mul_hom := by
    let A := atBase (projectiveAction hN) c
    change μ[A] ≫ asAut F hN c hc = _
    rw [← show fst A A * snd A A = μ[A] by rw [Hom.mul_def,lift_fst_snd,Category.id_comp],
      asAut_mul,Hom.mul_def]
    congr 1

end Projective
end NcCubic.Paper.RelativeFibre
