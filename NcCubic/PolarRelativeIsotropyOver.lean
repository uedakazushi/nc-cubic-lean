/- Viewing sections with a fixed structural map as morphisms over
the test scheme. This comparison does not require that the isotropy
scheme itself be an object in the chosen big fppf site. -/
module
public import NcCubic.PolarRelativeIsotropyGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

namespace Geometric
variable {T G U : Over Base} [GrpObj G] (a : PointAction G U) (x : T ⟶ U)


variable {D : Over Base} (u : D ⟶ T)

def overEquiv : Sections a x u ≃ (Over.mk u.left ⟶ groupScheme a x) where
  toFun z := Over.homMk z.val.left (congrArg (fun f => f.left) z.property)
  invFun z := ⟨Over.homMk z.left (by
    rw [← Over.w (projection a.groupoid x),← Category.assoc]
    change (z.left ≫ (groupScheme a x).hom) ≫ _ = _
    rw [Over.w]
    exact Over.w u),Over.OverMorphism.ext (Over.w z)⟩
  left_inv _ := Subtype.ext (Over.OverMorphism.ext rfl)
  right_inv _ := Over.OverMorphism.ext rfl

end Geometric
end NcCubic.Paper.RelativeFibre
