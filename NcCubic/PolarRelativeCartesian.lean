/- Cartesian object and arrow squares for morphisms of scheme
groupoids. For a strict square of discrete fibrations, cartesianness on
objects already implies cartesianness on arrows. -/
module
public import NcCubic.PolarRelativePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open Stacks.Groupoids
variable {W X Y Z : GroupoidScheme Base}

structure Cartesian (f : W.Hom X) (p : W.Hom Y) (q : X.Hom Z) (g : Y.Hom Z) : Prop where
  objects : IsPullback f.mapObjects.left p.mapObjects.left q.mapObjects.left g.mapObjects.left
  arrows : IsPullback f.mapArrows.left p.mapArrows.left q.mapArrows.left g.mapArrows.left

def SourceCartesian (p : W.Hom Y) : Prop :=
  IsPullback p.mapArrows.left W.source.left Y.source.left p.mapObjects.left

theorem cartesian_of_source (f : W.Hom X) (p : W.Hom Y) (q : X.Hom Z) (g : Y.Hom Z)
    (hp : SourceCartesian p) (hq : SourceCartesian q)
    (h : IsPullback f.mapObjects.left p.mapObjects.left q.mapObjects.left g.mapObjects.left)
    (e : f.mapArrows ≫ q.mapArrows = p.mapArrows ≫ g.mapArrows) :
    Cartesian f p q g := by
  unfold SourceCartesian at hp hq
  refine ⟨h,IsPullback.of_right ?_ ?_ hq.flip⟩
  · rw [f.map_source_left,g.map_source_left]
    exact (IsPullback.flip hp).paste_horiz h
  · rw [← Over.comp_left,← Over.comp_left,e]

open CartesianMonoidalCategory

theorem natural_square {G H A B C D : Over Base} [GrpObj G] [GrpObj H]
    {a : PointAction G A} {b : PointAction G B} {c : PointAction H C} {d : PointAction H D}
    (f : PointAction.Map a c) (p : PointAction.Map a b)
    (q : PointAction.Map c d) (g : PointAction.Map b d)
    (hp : p.group = 𝟙 _) (hq : q.group = 𝟙 _) (hfg : f.group = g.group)
    (h : IsPullback f.objects.left p.objects.left q.objects.left g.objects.left) :
    Cartesian f.hom p.hom q.hom g.hom := by
  refine cartesian_of_source _ _ _ _ (same_pullback p hp) (same_pullback q hq) h ?_
  change f.arrows ≫ q.arrows = p.arrows ≫ g.arrows
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Category.assoc,q.first,g.first,← Category.assoc,← Category.assoc,
      f.first,p.first,hp,hq,hfg,Category.comp_id,Category.comp_id]
  · have ho : f.objects ≫ q.objects = p.objects ≫ g.objects := Over.OverMorphism.ext h.w
    rw [Category.assoc,Category.assoc,q.source,g.source,← Category.assoc,← Category.assoc,
      f.source,p.source,Category.assoc,Category.assoc,ho]

end NcCubic.Paper.RelativeFibre
