/- A natural family of actions on test schemes gives an action of
the group object on the scheme. -/
module
public import NcCubic.PaperRelativeSchemeGroup
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ActionGroupoid

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

structure PointAction (G U : Over Base) [GrpObj G] where
  act : ∀ {T : Over Base}, (T ⟶ G) → (T ⟶ U) → (T ⟶ U)
  natural : ∀ {S T : Over Base} (f : S ⟶ T) (g : T ⟶ G) (x : T ⟶ U),
    f ≫ act g x = act (f ≫ g) (f ≫ x)
  one : ∀ {T : Over Base} (x : T ⟶ U), act 1 x = x
  mul : ∀ {T : Over Base} (g h : T ⟶ G) (x : T ⟶ U), act (g*h) x = act g (act h x)

namespace PointAction
variable {G U : Over Base} [GrpObj G] (a : PointAction G U)

@[instance_reducible] def moduleObj : ModObj G U where
  smul := a.act (fst G U) (snd G U)
  one_smul := by
    change η[G] ▷ U ≫ a.act _ _ = (λ_ U).hom
    rw [a.natural,whiskerRight_fst,whiskerRight_snd,leftUnitor_hom]
    rw [show fst (𝟙_ _) U ≫ η[G] = (1 : _ ⟶ G) from by
      rw [Hom.one_def,Subsingleton.elim (fst _ _) (toUnit _)]]
    exact a.one _
  mul_smul := by
    change μ[G] ▷ U ≫ a.act _ _ =
      (α_ G G U).hom ≫ G ◁ a.act (fst G U) (snd G U) ≫ a.act _ _
    have he : fst (G ⊗ G) U ≫ μ[G] =
        (fst _ _ ≫ fst G G) * (fst _ _ ≫ snd G G) := by
      rw [Hom.mul_def,← comp_lift,lift_fst_snd,Category.comp_id]
    simp only [a.natural,whiskerRight_fst,whiskerRight_snd,whiskerLeft_fst,whiskerLeft_snd,
      associator_hom_fst,associator_hom_snd_fst,associator_hom_snd_snd,he,a.mul]

theorem moduleObj_act {T : Over Base} (g : T ⟶ G) (x : T ⟶ U) :
    let := a.moduleObj
    lift g x ≫ γ[G,U] = a.act g x := by
  change lift g x ≫ a.act (fst G U) (snd G U) = _
  rw [a.natural,lift_fst,lift_snd]

end PointAction
end NcCubic.Paper.RelativeScheme
