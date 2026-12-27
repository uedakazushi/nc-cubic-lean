/- A source-cartesian map of groupoids is injective on the
stabilizer of any test object. When both stabilizers are finite over
the test scheme this is a closed immersion. -/
module
public import NcCubic.PolarRelativeGeometric

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Geometric
variable {T : Over Base} (G : GroupoidScheme Base) (x : T ⟶ G.objects)

theorem source : arrow G x ≫ G.source = projection G x ≫ x := by
  have h := congrArg (· ≫ fst _ _) (pullback.condition (f := endpoints G) (g := lift x x))
  rw [Category.assoc,Category.assoc,endpoints,lift_fst,lift_fst] at h
  exact h

theorem target : arrow G x ≫ G.target = projection G x ≫ x := by
  have h := congrArg (· ≫ snd _ _) (pullback.condition (f := endpoints G) (g := lift x x))
  rw [Category.assoc,Category.assoc,endpoints,lift_snd,lift_snd] at h
  exact h

variable {G} {H : GroupoidScheme Base} (f : G.Hom H)

def map : isotropy G x ⟶ isotropy H (x ≫ f.mapObjects) :=
  pullback.lift (arrow G x ≫ f.mapArrows) (projection G x) (by
    rw [endpoints,comp_lift,comp_lift,Category.assoc,f.map_source,
      ← Category.assoc,source,Category.assoc,Category.assoc,f.map_target,
      ← Category.assoc (arrow G x) G.target,target,Category.assoc])

theorem map_arrow :
    map x f ≫ arrow H (x ≫ f.mapObjects) = arrow G x ≫ f.mapArrows := pullback.lift_fst _ _ _

theorem map_projection :
    map x f ≫ projection H (x ≫ f.mapObjects) = projection G x := pullback.lift_snd _ _ _

theorem mono (hf : SourceCartesian f) : Mono (map x f).left := by
  constructor
  intro V u v e
  have hp := congrArg (· ≫ (projection H (x ≫ f.mapObjects)).left) e
  rw [Category.assoc,Category.assoc,← Over.comp_left,map_projection] at hp
  refine (square G x).hom_ext ?_ hp
  apply IsPullback.hom_ext hf
  · have ha := congrArg (· ≫ (arrow H (x ≫ f.mapObjects)).left) e
    rw [Category.assoc,Category.assoc,← Over.comp_left,map_arrow,Over.comp_left] at ha
    rwa [Category.assoc,Category.assoc]
  rw [Category.assoc,Category.assoc,← Over.comp_left,source,Over.comp_left,
    ← Category.assoc,hp,Category.assoc]

theorem closed (hf : SourceCartesian f) (hx : IsFinite (projection G x).left)
    (hy : IsFinite (projection H (x ≫ f.mapObjects)).left) : IsClosedImmersion (map x f).left := by
  have : IsFinite ((map x f).left ≫ (projection H (x ≫ f.mapObjects)).left) := by
    rw [← Over.comp_left,map_projection]
    exact hx
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ (projection H (x ≫ f.mapObjects)).left,mono x f hf⟩

end Geometric
end NcCubic.Paper.RelativeFibre
