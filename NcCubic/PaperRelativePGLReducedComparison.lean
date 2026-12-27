/- The induced action groupoid is a full subgroupoid. A smooth
equivariant change of presentation restricts to a cartesian square
on both objects and arrows, preserving full faithfulness. -/
module
public import NcCubic.PaperRelativePGLReducedAction
public import NcCubic.PaperRelativePGLReducedChange
public import NcCubic.PaperRelativePGLCartesian
public import NcCubic.PolarRelativeCartesian

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativeFibre
open CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {G H X Y T : Over Base} [GrpObj G] [GrpObj H]
  {a : PointAction G X} {b : PointAction H Y} (S : Set X.left) (h : IsLocallyClosed S)
  (hs : Smooth G.hom) (ht : Stable S a)

theorem equivariance (g : T ⟶ G) (x : T ⟶ obj S h) :
    (action S h a hs ht).act g x ≫ incl S h = a.act g (x ≫ incl S h) :=
  equivariant S h a hs ht g x

theorem full : FullyFaithful (embedding S h a hs ht).hom := by
  apply full_of_unique_lifts
  · intro T g x y e
    exact ⟨g,Category.comp_id g,(cancel_mono (incl S h)).mp
      ((equivariance S h hs ht g x).trans e)⟩
  · intro T g k _ e _
    exact (cancel_mono (𝟙 G)).mp e

variable (f : PointAction.Map b a) (hu : Smooth H.hom)

include ht in
theorem stable_change : Stable (f.objects.left ⁻¹' S) b := by
  intro z
  change (b.groupoid.source ≫ f.hom.mapObjects).left z ∈ S ↔
    (b.groupoid.target ≫ f.hom.mapObjects).left z ∈ S
  rw [← f.hom.map_source,← f.hom.map_target]
  exact ht _

abbrev changed := action _ (h.preimage f.objects.left.continuous) b hu (stable_change S ht f)
abbrev changedInclusion := embedding _ (h.preimage f.objects.left.continuous) b hu (stable_change S ht f)

def comparison : PointAction.Map (changed S h ht f hu) (action S h a hs ht) where
  group := f.group
  objects := change S h f.objects
  one := f.one
  mul := f.mul
  equivariant g x := by
    apply (cancel_mono (incl S h)).mp
    rw [Category.assoc,change_incl,equivariance S h hs ht,Category.assoc,change_incl,
      ← Category.assoc,← Category.assoc]
    exact (congrArg (· ≫ f.objects)
      (equivariance _ (h.preimage f.objects.left.continuous) hu (stable_change S ht f) g x)).trans
      (f.equivariant _ _)

theorem cartesian (hp : Smooth f.objects.left) :
    Cartesian (comparison S h hs ht f hu).hom (changedInclusion S h ht f hu).hom
      (embedding S h a hs ht).hom f.hom :=
  natural_square _ _ _ _ rfl rfl rfl (scheme_pullback S h f.objects hp).flip

end NcCubic.Paper.RelativePGL.Stratum
