/- The residual gerbe presentation by the stabilizer acting on the
base point, and the corresponding presentation above it. -/
module
public import NcCubic.PolarRelativeCompare
public import NcCubic.PolarRelativeEquivariant

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory Stacks.Groupoids
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}

local instance autGrp : GrpObj (AutScheme F) := (constantGroupScheme (group F) Base).grp

theorem fixed_groupoid :
    ProjectiveAut.presentation F hN = (fixedAction F hN).groupoid := by
  let := constantGroupSchemeModObj (Poisson F) (ProjectiveAut.act F hN)
  apply groupoid_comparison (AutScheme F) (Poisson F)
  change lift (fst _ _) (snd _ _) ≫ γ[AutScheme F,Poisson F] = _
  rw [lift_fst_snd,Category.id_comp]

def gerbeAction : PointAction (AutScheme F) pt where
  act _ z := z
  natural _ _ _ := rfl
  one _ := rfl
  mul _ _ _ := rfl

abbrev gerbe := (gerbeAction F).groupoid

theorem gerbe_relation :
    SchemeOrbit.relation pt (1 : group F →* Aut pt) = gerbe F := by
  let := constantGroupSchemeModObj pt (1 : group F →* Aut pt)
  apply groupoid_comparison (AutScheme F) pt
  exact unique _ _

def gerbeToCubic : PointAction.Map (gerbeAction F) (RelativeScheme.action hN) where
  group := stabilizerMap F
  objects := point F hN
  one := stabilizer_one F
  mul := stabilizer_mul F
  equivariant g z := ((fixes_iff F hN _ z).mpr ⟨g,rfl⟩).symm

def fixedToPair : PointAction.Map (fixedAction F hN) (pairAction hN) where
  group := stabilizerMap F
  objects := inclusion F hN
  one := stabilizer_one F
  mul := stabilizer_mul F
  equivariant g x := RelativeFibre.equivariant F hN g x

def fixedToGerbe :=
  PointAction.same (fixedAction F hN) (gerbeAction F) (toPoint _) (fun _ _ => unique _ _)

theorem gerbe_source : IsPullback (fixedToGerbe F hN).hom.mapArrows.left
    (fixedAction F hN).groupoid.source.left (gerbe F).source.left
    (fixedToGerbe F hN).hom.mapObjects.left :=
  same_pullback (fixedToGerbe F hN) rfl

end NcCubic.Paper.RelativeFibre
