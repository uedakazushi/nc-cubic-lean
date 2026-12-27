/- Yoneda form of the stabilizer map. Its domain is the actual finite
constant group scheme associated to the projective automorphism group. -/
module
public import NcCubic.PolarRelativeStabilizer
public import NcCubic.PaperAutGroupSections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}

abbrev AutScheme := SchemeOrbit.Constant (group F)

def stabilizerMap : AutScheme F ⟶ object (n + 1) :=
  (value (n + 1) (AutScheme F)).symm (embed _ (SchemeAut.groupEquiv F _ (𝟙 _)))

theorem stabilizer_value (g : T ⟶ AutScheme F) :
    value (n + 1) T (g ≫ stabilizerMap F) = embed _ (SchemeAut.groupEquiv F T g) := by
  rw [value_comp,stabilizerMap,MulEquiv.apply_symm_apply]
  apply embed_base
  · exact congrArg Subtype.val (fixedCubic_base F (pull g))
  · simpa only [Category.comp_id] using
      (SchemeAut.groupEquiv_natural F g (𝟙 (AutScheme F))).symm

theorem stabilizer_constant (T : Over Base) (p : group F) :
    value (n + 1) T (SchemeAut.sectionOf T p ≫ stabilizerMap F) =
      Point.change (Change.base (algebraMap ℂ (Global T)) (ProjectiveAut.lift F p)) := by
  rw [stabilizer_value,SchemeAut.groupEquiv_constant]
  exact change_of_lift _ _ _ (ProjectiveAut.base_mem F _ (ProjectiveAut.lift_mem F p))
    (congrArg (Matrix.ProjGenLinGroup.map _) (ProjectiveAut.project_lift F p))

instance : Mono (stabilizerMap F) where
  right_cancellation {T} x y e := by
    have h := congrArg (value (n + 1) T) e
    rw [stabilizer_value,stabilizer_value] at h
    exact (SchemeAut.groupEquiv F T).injective (embed_injective _ h)

theorem stabilizer_one (T : Over Base) : (1 : T ⟶ AutScheme F) ≫ stabilizerMap F = 1 := by
  apply (value (n + 1) T).injective
  rw [stabilizer_value,map_one,map_one,map_one]

theorem stabilizer_mul (x y : T ⟶ AutScheme F) :
    (x*y) ≫ stabilizerMap F = (x ≫ stabilizerMap F) * (y ≫ stabilizerMap F) := by
  apply (value (n + 1) T).injective
  rw [stabilizer_value,map_mul,map_mul,map_mul,stabilizer_value,stabilizer_value]

theorem stabilizer_range (x : T ⟶ object (n + 1)) :
    value (n + 1) T x • fixedCubic F (Global T) = fixedCubic F (Global T) ↔
      ∃ g : T ⟶ AutScheme F, g ≫ stabilizerMap F = x := by
  rw [embed_range]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(SchemeAut.groupEquiv F T).symm p,(value (n + 1) T).injective ?_⟩
    rw [stabilizer_value,MulEquiv.apply_symm_apply,hp]
  · rintro ⟨g,rfl⟩
    exact ⟨_,(stabilizer_value F g).symm⟩

end NcCubic.Paper.RelativeFibre
