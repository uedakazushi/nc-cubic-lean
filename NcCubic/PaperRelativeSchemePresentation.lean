/- Smooth action groupoids for smooth cubics and smooth Poisson
pairs. Their forgetful functor is cartesian on arrows. -/
module
public import NcCubic.PaperRelativeSchemeMorphism
public import NcCubic.PaperRelativeSchemeStable
public import NcCubic.PaperRelativeSchemeSmooth

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open SchemeOrbit RelativeGroup
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G U V : Over Base} [GrpObj G] {N : ℕ} [NeZero N]

theorem action_square (G U : Over Base) :
    IsPullback (fst G U).left (snd G U).left G.hom U.hom :=
  IsPullback.of_hasPullback _ _

theorem same_pullback {a : PointAction G U} {b : PointAction G V} (f : PointAction.Map a b)
    (hf : f.group = 𝟙 _) :
    IsPullback f.hom.mapArrows.left a.groupoid.source.left b.groupoid.source.left
      f.hom.mapObjects.left := by
  change IsPullback f.arrows.left (snd G U).left (snd G V).left f.objects.left
  apply IsPullback.of_right _ f.hom.map_source_left (action_square G V)
  change IsPullback (f.arrows.left ≫ (fst G V).left) (snd G U).left G.hom
    (f.objects.left ≫ V.hom)
  rw [← Over.comp_left,PointAction.Map.first,hf,Category.comp_id,Over.w]
  exact action_square G U

abbrev cubicPresentation (hN : 0 < N) := (action hN).groupoid
abbrev pairPresentation (hN : 0 < N) := (pairAction hN).groupoid

def forget (hN : 0 < N) := PointAction.same (pairAction hN) (action hN) (projection hN)
  (fun g x => projection_act hN g x)

theorem forget_pullback (hN : 0 < N) :
    IsPullback (forget hN).hom.mapArrows.left (pairPresentation hN).source.left
      (cubicPresentation hN).source.left (projection hN).left :=
  same_pullback (forget hN) rfl

theorem source_relative (hN : 0 < N) (a : PointAction (object N) U) :
    SmoothOfRelativeDimension (N^2) a.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (N^2))
    (action_square (object N) U) (smooth_dimension hN)

theorem source_smooth (hN : 0 < N) (a : PointAction (object N) U) :
    Smooth a.groupoid.source.left := by
  have := source_relative hN a
  exact SmoothOfRelativeDimension.smooth (N^2) _

theorem source_geometric (a : PointAction (object N) U) :
    GeometricallyIrreducible a.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
    (action_square (object N) U) (geometric N)

end NcCubic.Paper.RelativeScheme
