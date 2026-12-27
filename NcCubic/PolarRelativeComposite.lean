/- Composition and pasting for scheme presentations. These allow
the point and gerbe squares to be read directly on the projective
linear quotient. -/
module
public import NcCubic.PolarRelativeFull

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open Stacks.Groupoids CartesianMonoidalCategory
variable {W X Y Z U V : GroupoidScheme Base}

def composite (f : W.Hom X) (g : X.Hom Y) : W.Hom Y where
  mapObjects := f.mapObjects ≫ g.mapObjects
  mapArrows := f.mapArrows ≫ g.mapArrows
  map_source := by rw [Category.assoc,g.map_source,← Category.assoc,f.map_source,Category.assoc]
  map_target := by rw [Category.assoc,g.map_target,← Category.assoc,f.map_target,Category.assoc]
  map_identity := by rw [Category.assoc,g.map_identity,← Category.assoc,f.map_identity,Category.assoc]
  map_comp T x y e h := by
    have w : (x ≫ f.mapArrows) ≫ X.source = (y ≫ f.mapArrows) ≫ X.target := by
      rw [Category.assoc,Category.assoc,f.map_source,f.map_target,← Category.assoc,e,Category.assoc]
    rw [← Category.assoc,f.map_comp T x y e w]
    have k : ((x ≫ f.mapArrows) ≫ g.mapArrows) ≫ Y.source =
        ((y ≫ f.mapArrows) ≫ g.mapArrows) ≫ Y.target := by
      rw [Category.assoc x,Category.assoc y]
      exact h
    rw [g.map_comp _ _ _ w k]
    simp only [Category.assoc]

theorem Cartesian.paste {i : W.Hom X} {p : W.Hom Y} {q : X.Hom Z}
    {j : Y.Hom Z} {k : X.Hom U} {m : U.Hom V} {l : Z.Hom V}
    (h : Cartesian i p q j) (h' : Cartesian k q m l) :
    Cartesian (composite i k) p m (composite j l) :=
  ⟨h.objects.paste_horiz h'.objects,h.arrows.paste_horiz h'.arrows⟩

theorem FullyFaithful.comp {i : W.Hom X} {j : X.Hom Y}
    (hi : FullyFaithful i) (hj : FullyFaithful j) : FullyFaithful (composite i j) := by
  have he : both (i.mapObjects ≫ j.mapObjects) = both i.mapObjects ≫ both j.mapObjects := by
    rw [both,both,both,comp_lift,lift_fst_assoc,lift_snd_assoc,Category.assoc,Category.assoc]
  change IsPullback (i.mapArrows ≫ j.mapArrows) _ _ (both (i.mapObjects ≫ j.mapObjects))
  rw [he]
  exact IsPullback.paste_horiz hi hj

end NcCubic.Paper.RelativeFibre
