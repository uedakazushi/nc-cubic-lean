/- Forgetting an equivariant decoration for a fixed acting group
gives the inclusion of stabilizers on all test schemes. -/
module
public import NcCubic.PolarRelativeIsotropySections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace Geometric
variable {T D G U V : Over Base} [GrpObj G] {a : PointAction G U} {b : PointAction G V}
    (f : PointAction.Map a b) (x : T ⟶ U) (u : D ⟶ T)

def onSections (z : Sections a x u) : Sections b (x ≫ f.objects) u :=
  ⟨z.val ≫ map (G := a.groupoid) (H := b.groupoid) x f.hom,by
    change (_ ≫ _) ≫ projection b.groupoid (x ≫ f.hom.mapObjects) = _
    rw [Category.assoc,map_projection,z.property]⟩

theorem equiv_map (z : Sections a x u) :
    (equiv b (x ≫ f.objects) u (onSections f x u z)).val = (equiv a x u z).val ≫ f.group := by
  change ((z.val ≫ map (G := a.groupoid) (H := b.groupoid) x f.hom) ≫ arrow b.groupoid (x ≫ f.hom.mapObjects)) ≫ fst G V =
    ((z.val ≫ arrow a.groupoid x) ≫ fst G U) ≫ f.group
  rw [Category.assoc z.val,map_arrow,← Category.assoc]
  change ((z.val ≫ arrow a.groupoid x) ≫ f.arrows) ≫ fst G V = _
  rw [Category.assoc,f.first,← Category.assoc]

theorem fixes_le (hf : f.group = 𝟙 G) : fixes a x u ≤ fixes b (x ≫ f.objects) u := by
  intro m hm
  obtain ⟨z,hz⟩ := (equiv a x u).surjective ⟨m,hm⟩
  have e := equiv_map f x u z
  rw [hz,hf,Category.comp_id] at e
  change (equiv b (x ≫ f.objects) u (onSections f x u z)).val = m at e
  rw [← e]
  exact (equiv b (x ≫ f.objects) u (onSections f x u z)).property

theorem induced_inclusion (hf : f.group = 𝟙 G) (z : Sections a x u) :
    equiv b (x ≫ f.objects) u (onSections f x u z) =
      Subgroup.inclusion (fixes_le f x u hf) (equiv a x u z) := by
  apply Subtype.ext
  exact (equiv_map f x u z).trans (by rw [hf,Category.comp_id]; rfl)

end Geometric
end NcCubic.Paper.RelativeFibre
