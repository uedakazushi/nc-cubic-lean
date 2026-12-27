/- The stabilizer group scheme represents the automorphisms of
a presented object of the quotient stack on the fppf slice. -/
module
public import NcCubic.PolarRelativeIsotropySite
public import NcCubic.PolarRelativeIsotropyOver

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


abbrev groupPresheaf : (Over T)ᵒᵖ ⥤ Type :=
  (Over.post (BigFppfOver.toScheme C Base h.base)).op ⋙ yoneda.obj (groupScheme a ((A).map x))

def isotropyIso : arrowFiberOver h.realization T x x ≅ groupPresheaf a h x := by
  refine NatIso.ofComponents (fun V => ((loopSectionEquiv a h x V.unop).trans
    (overEquiv a ((A).map x) ((A).map V.unop.hom))).toIso) ?_
  intro V W f
  ext z
  apply Over.OverMorphism.ext
  exact congrArg (fun k => k.left) (section_natural a h x V.unop f.unop z)

abbrev presented : (quotientStack h.realization).p.Fiber T :=
  (pointwiseToQuotientStackFiber h.realization T).obj x

def automorphismIso :
    (groupPresheaf a h x ⋙ uliftFunctor.{1,0}) ≅
      (quotientStack h.realization).p.isomPresheaf (presented a h x) (presented a h x) :=
  (CategoryTheory.Functor.isoWhiskerRight (isotropyIso a h x).symm uliftFunctor) ≪≫
    isomPresheafPullbackIso h.realization T x x (presented a h x) (presented a h x) rfl rfl

end Geometric
end NcCubic.Paper.RelativeFibre
