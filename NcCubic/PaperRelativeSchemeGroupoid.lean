/- The action groupoid in the category of schemes over the field.
The formulas on test objects identify both projections and composition. -/
module
public import NcCubic.PaperRelativeSchemePointAction
public import NcCubic.StackQuotientOrbit

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme.PointAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G U : Over Base} [GrpObj G] (a : PointAction G U)

def target : G ⊗ U ⟶ U := a.act (fst G U) (snd G U)
def inverse : G ⊗ U ⟶ G ⊗ U := lift (fst G U)⁻¹ a.target

def compose : pullback (snd G U) a.target ⟶ G ⊗ U :=
  lift ((pullback.fst _ _ ≫ fst G U) * (pullback.snd _ _ ≫ fst G U))
    (pullback.snd _ _ ≫ snd G U)

theorem target_apply {T : Over Base} (f : T ⟶ G ⊗ U) :
    f ≫ a.target = a.act (f ≫ fst G U) (f ≫ snd G U) := a.natural _ _ _

theorem target_lift {T : Over Base} (g : T ⟶ G) (x : T ⟶ U) :
    lift g x ≫ a.target = a.act g x := by rw [target_apply,lift_fst,lift_snd]

theorem compose_lift {T : Over Base} (f g : T ⟶ G ⊗ U) (w : f ≫ snd G U = g ≫ a.target) :
    pullback.lift f g w ≫ a.compose = lift ((f ≫ fst G U) * (g ≫ fst G U)) (g ≫ snd G U) := by
  rw [compose,comp_lift,MonObj.comp_mul,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
    pullback.lift_snd_assoc]

def groupoid : Stacks.Groupoids.GroupoidScheme Base where
  objects := U
  arrows := G ⊗ U
  source := snd G U
  target := a.target
  identity := lift 1 (𝟙 U)
  inverse := a.inverse
  comp := a.compose
  source_identity := lift_snd _ _
  target_identity := (a.target_lift _ _).trans (a.one _)
  source_inverse := lift_snd _ _
  target_inverse := by
    rw [inverse,target_lift,target,← a.mul,inv_mul_cancel,a.one]
  source_comp := lift_snd _ _
  target_comp := by
    rw [compose,target_lift,a.mul,← a.target_apply,← pullback.condition,a.target_apply]
  left_identity T f w := by
    rw [compose_lift,Category.assoc,Category.assoc,lift_fst,MonObj.comp_one,MonObj.comp_one,
      one_mul,← comp_lift,lift_fst_snd,Category.comp_id]
  right_identity T f w := by
    rw [compose_lift,Category.assoc,Category.assoc,lift_fst,MonObj.comp_one,MonObj.comp_one,
      mul_one,Category.assoc,Category.assoc,lift_snd,Category.comp_id,← comp_lift,lift_fst_snd,Category.comp_id]
  left_inverse T f w := by
    rw [compose_lift,Category.assoc,inverse,lift_fst,GrpObj.comp_inv,inv_mul_cancel,
      comp_lift,MonObj.comp_one,Category.comp_id,comp_lift,MonObj.comp_one]
  right_inverse T f w := by
    rw [compose_lift,Category.assoc,inverse,lift_fst,GrpObj.comp_inv,mul_inv_cancel,
      Category.assoc,lift_snd,comp_lift,MonObj.comp_one,Category.comp_id,comp_lift,MonObj.comp_one]
  assoc T f g h wfg wgh w₁ w₂ := by
    rw [compose_lift,compose_lift,compose_lift,compose_lift,lift_fst,lift_fst,lift_snd,mul_assoc]

end NcCubic.Paper.RelativeScheme.PointAction
