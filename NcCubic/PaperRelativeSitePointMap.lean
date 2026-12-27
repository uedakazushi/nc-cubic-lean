/- For a morphism of action groupoids the induced functor, computed in
the chosen models, applies the prescribed group homomorphism. -/
module
public import NcCubic.PaperRelativeSiteMap
public import NcCubic.PaperRelativeSiteFrames
public import NcCubic.PolarRelativeRealize

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Stack RelativeFibre RelativeFibre.Descent
open SchemeOrbit RelativeScheme CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

variable {C : BigFppfSite.{0}} {G H U W : Over Base} [GrpObj G] [GrpObj H]
    {a : PointAction G U} {b : PointAction H W}
    (h : StackQuotient.Suitable C a.groupoid) (k : StackQuotient.Suitable C b.groupoid)
    (f : PointAction.Map a b) {T : BigFppfOver C Base h.base}
    (m : Model (quotientStack h.realization)) (l : Model (quotientStack k.realization))
    {x y : T ⟶ h.objectSite} {z w : T ⟶ k.objectSite}

local notation "A" => Space.siteToOver C h.base
local notation "R" => realize h k f.hom

theorem group_onArrow (e : (evaluation R T).obj x = z) (d : (evaluation R T).obj y = w)
    (r : obj a h m x ⟶ obj a h m y) :
    (actionEquiv b k z w l (onArrow R T m l e d r)).val =
      (actionEquiv a h x y m r).val ≫ f.group := by
  have he := congrArg (A).map (section_onArrow R T m l e d r)
  change (A).map (sectionEquiv k.realization l z w (onArrow R T m l e d r)).val =
    (A).map (sectionEquiv h.realization m x y r).val ≫ f.arrows at he
  change (A).map (sectionEquiv k.realization l z w (onArrow R T m l e d r)).val ≫ fst H W =
    ((A).map (sectionEquiv h.realization m x y r).val ≫ fst G U) ≫ f.group
  rw [he,Category.assoc,f.first,Category.assoc]

end NcCubic.Paper.RelativeArrows.Families
