/- Passage from cartesian squares of schemes over the base to
cartesian squares of their Yoneda presheaves on the big fppf site. -/
module
public import NcCubic.StackQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealizationHom

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {W X Y Z : Over S}

theorem yoneda_pullback (hS : C.Contains S) (hW : C.Contains W.left) (hX : C.Contains X.left)
    (hY : C.Contains Y.left) (hZ : C.Contains Z.left) (f : W ⟶ X) (p : W ⟶ Y)
    (q : X ⟶ Z) (g : Y ⟶ Z) (h : IsPullback f.left p.left q.left g.left) :
    IsPullback (yoneda.map (schemeSiteMap C hS hW hX f))
      (yoneda.map (schemeSiteMap C hS hW hY p))
      (yoneda.map (schemeSiteMap C hS hX hZ q))
      (yoneda.map (schemeSiteMap C hS hY hZ g)) := by
  apply IsPullback.map yoneda
  apply IsPullback.of_map_of_faithful (Space.siteToOver C hS)
  apply IsPullback.of_map_of_faithful (Over.forget S)
  exact h

variable {G H : GroupoidScheme S}

abbrev realize (hG : Suitable C G) (hH : Suitable C H) (f : G.Hom H) :
    GroupoidInAlgebraicSpaces.Hom hG.realization hH.realization :=
  f.realization C hG.base hG.objects hG.arrows hG.pairs hH.objects hH.arrows hH.pairs

theorem realize_source (hG : Suitable C G) (hH : Suitable C H) (f : G.Hom H)
    (h : IsPullback f.mapArrows.left G.source.left H.source.left f.mapObjects.left) :
    IsPullback (realize hG hH f).toGroupoidHom.mapArrows hG.realization.source.hom
      hH.realization.source.hom (realize hG hH f).toGroupoidHom.mapObjects :=
  yoneda_pullback hG.base hG.arrows hH.arrows hG.objects hH.objects _ _ _ _ h

end NcCubic.Paper.RelativeFibre
