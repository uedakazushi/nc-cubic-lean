/- The point fibre. A scheme is presented here by the action of the
terminal group scheme. Its source is an isomorphism and each object has
just the identity arrow. -/
module
public import NcCubic.PolarRelativeCartesian
public import NcCubic.PolarRelativeFibre

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProjectiveAut (Poisson)
open CartesianMonoidalCategory Stacks.Groupoids
variable {T : Over Base}

local instance ptGrp : GrpObj pt := inferInstanceAs (GrpObj (𝟙_ (Over Base)))

def discrete (U : Over Base) : PointAction pt U where
  act _ x := x
  natural _ _ _ := rfl
  one _ := rfl
  mul _ _ _ := rfl

abbrev schemePresentation (U : Over Base) := (discrete U).groupoid

theorem source_iso (U : Over Base) : IsIso (schemePresentation U).source := by
  change IsIso (snd pt U)
  refine ⟨lift (toPoint U) (𝟙 U),?_,lift_snd _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact unique _ _
  · rw [Category.assoc,lift_snd,Category.comp_id,Category.id_comp]

theorem only_identity (U : Over Base) (x : T ⟶ (schemePresentation U).arrows) :
    x = (x ≫ (schemePresentation U).source) ≫ (schemePresentation U).identity := by
  have := source_iso U
  rw [← cancel_mono (schemePresentation U).source,Category.assoc _ (schemePresentation U).identity,
    GroupoidScheme.source_identity,Category.comp_id]

def fromDiscrete {G U V : Over Base} [GrpObj G] (a : PointAction G V) (f : U ⟶ V) :
    PointAction.Map (discrete U) a where
  group := 1
  objects := f
  one _ := MonObj.comp_one _
  mul _ _ := by simp only [MonObj.comp_one,one_mul]
  equivariant g x := by rw [MonObj.comp_one,a.one]; rfl

variable {N : ℕ} [NeZero N] (F : Equation N ℂ) (hN : 0 < N)

def schemeToPair := fromDiscrete (pairAction hN) (inclusion F hN)
def schemeToCubic := fromDiscrete (RelativeScheme.action hN) (point F hN)
def schemeToPoint (U : Over Base) :=
  PointAction.same (discrete U) (discrete pt) (toPoint _) (fun _ _ => rfl)

theorem point_cartesian :
    Cartesian (schemeToPair F hN).hom (schemeToPoint (Poisson F)).hom (RelativeScheme.forget hN).hom
      (schemeToCubic F hN).hom :=
  natural_square (schemeToPair F hN) (schemeToPoint (Poisson F)) (RelativeScheme.forget hN)
    (schemeToCubic F hN) rfl rfl rfl (scheme_fibre F hN)

end NcCubic.Paper.RelativeFibre
