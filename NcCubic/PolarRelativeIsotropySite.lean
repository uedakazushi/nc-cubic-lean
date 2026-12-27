/- The arrow sections fixing a presented point are the
sections of its isotropy scheme on the slice of the fppf site. -/
module
public import NcCubic.PolarRelativeLoops
public import NcCubic.PolarRelativeIsotropyGroup
public import NcCubic.PolarRelativeRealize

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme Opposite CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Geometric
variable {C : BigFppfSite.{0}} {G U : Over Base} [GrpObj G]
    (a : PointAction G U) (h : Suitable C a.groupoid) {T : BigFppfOver C Base h.base}
    (x : T ⟶ h.objectSite) (V : Over T)

local notation "A" => Space.siteToOver C h.base


def loopSection (z : Descent.Loops h.realization T x V) :
    Sections a ((A).map x) ((A).map V.hom) := by
  have hs : (A).map z.val ≫ a.groupoid.source = (A).map V.hom ≫ (A).map x :=
    congrArg (A).map z.property.1
  have ht : (A).map z.val ≫ a.groupoid.target = (A).map V.hom ≫ (A).map x :=
    congrArg (A).map z.property.2
  have e : (A).map z.val ≫ endpoints a.groupoid = (A).map V.hom ≫ lift ((A).map x) ((A).map x) := by
    rw [endpoints,comp_lift,comp_lift,hs,ht]
  exact ⟨pullback.lift _ _ e,pullback.lift_snd _ _ _⟩

theorem loopSection_arrow (z : Descent.Loops h.realization T x V) :
    (loopSection a h x V z).val ≫ arrow a.groupoid ((A).map x) = (A).map z.val :=
  pullback.lift_fst _ _ _

theorem loopSection_bijective : Function.Bijective (loopSection a h x V) := by
  constructor
  · intro z w e
    apply Subtype.ext
    apply (A).map_injective
    rw [← loopSection_arrow a h x V z,← loopSection_arrow a h x V w,e]
  intro z
  obtain ⟨r,hr⟩ := (A).map_surjective (X := V.left) (Y := h.arrowSite)
    (z.val ≫ arrow a.groupoid ((A).map x))
  have hs : (A).map r ≫ a.groupoid.source = (A).map V.hom ≫ (A).map x := by
    rw [hr,Category.assoc,source,← Category.assoc,z.property]
  have ht : (A).map r ≫ a.groupoid.target = (A).map V.hom ≫ (A).map x := by
    rw [hr,Category.assoc,target,← Category.assoc,z.property]
  let w : Descent.Loops h.realization T x V := ⟨r,(A).map_injective hs,(A).map_injective ht⟩
  refine ⟨w,Subtype.ext (pullback.hom_ext ?_ ?_)⟩
  · exact (loopSection_arrow a h x V w).trans hr
  exact (loopSection a h x V w).property.trans z.property.symm

def loopSectionEquiv : (arrowFiberOver h.realization T x x).obj (op V) ≃
    Sections a ((A).map x) ((A).map V.hom) :=
  (Descent.loopEquiv h.realization T x V).trans (Equiv.ofBijective _
    (loopSection_bijective a h x V))

theorem section_natural {W : Over T} (f : W ⟶ V)
    (z : (arrowFiberOver h.realization T x x).obj (op V)) :
    (loopSectionEquiv a h x W ((arrowFiberOver h.realization T x x).map f.op z)).val =
      (A).map f.left ≫ (loopSectionEquiv a h x V z).val := by
  apply pullback.hom_ext
  · change _ ≫ arrow a.groupoid ((A).map x) = _ ≫ arrow a.groupoid ((A).map x)
    rw [Category.assoc,loopSectionEquiv,loopSectionEquiv]
    change (loopSection a h x W _).val ≫ _ = (A).map f.left ≫ (loopSection a h x V _).val ≫ _
    rw [loopSection_arrow,loopSection_arrow,Descent.loop_natural]
    rfl
  change _ ≫ projection a.groupoid ((A).map x) = _ ≫ projection a.groupoid ((A).map x)
  rw [Category.assoc,(loopSectionEquiv a h x V z).property,
    (loopSectionEquiv a h x W _).property,← CategoryTheory.Functor.map_comp,Over.w]

end Geometric
end NcCubic.Paper.RelativeFibre
