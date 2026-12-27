/- The slice is chosen on the given big fppf site. Its fibre
product can be taken in the site and read in schemes over S. -/
module
public import NcCubic.StackQuotientRealization

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
open Space (siteToOver schemeSiteMap schemeSiteObject)
variable {C : BigFppfSite.{0}} {hS : C.Contains S}

theorem over_pullback {T X Y Z : BigFppfOver C S hS} {a : T ⟶ X} {b : T ⟶ Y}
    {r : X ⟶ Z} {s : Y ⟶ Z} (h : IsPullback a b r s) :
    let F := siteToOver C hS
    IsPullback (F.map a) (F.map b) (F.map r) (F.map s) := by
  let F := siteToOver C hS
  apply IsPullback.of_map (Over.forget S)
  · rw [← F.map_comp, ← F.map_comp,h.w]
  · exact h.map (BigFppfOver.toScheme C S hS)

variable (H : Suitable C G)
abbrev source : H.arrowSite ⟶ H.objectSite :=
  schemeSiteMap C H.base H.arrows H.objects G.source
abbrev target : H.arrowSite ⟶ H.objectSite :=
  schemeSiteMap C H.base H.arrows H.objects G.target

/-- A single slice whose saturation is all of the object scheme. -/
structure Cover where
  Z : BigFppfOver C S H.base
  ι : Z ⟶ H.objectSite
  D : BigFppfOver C S H.base
  a : D ⟶ H.arrowSite
  b : D ⟶ Z
  cartesian : IsPullback a b (source H) ι
  etale : Etale ((BigFppfOver.toScheme C S H.base).map (a ≫ target H))
  surjective : Surjective ((BigFppfOver.toScheme C S H.base).map (a ≫ target H))

theorem over_square {D Z : BigFppfOver C S H.base} {a : D ⟶ H.arrowSite} {b : D ⟶ Z}
    {ι : Z ⟶ H.objectSite} (h : IsPullback a b (source H) ι) :
    let F := siteToOver C H.base
    IsPullback (F.map a) (F.map b) G.source (F.map ι) := by
  exact over_pullback h

theorem covers {D : BigFppfOver C S H.base} (a : D ⟶ H.arrowSite)
    (hs : ∀ e : G.arrows.left, ∃ x : (BigFppfOver.toScheme C S H.base).obj D,
      ((BigFppfOver.toScheme C S H.base).map a ≫ G.target.left) x = G.target.left e) :
    Surjective ((BigFppfOver.toScheme C S H.base).map (a ≫ target H)) := by
  constructor
  intro y
  obtain ⟨x,hx⟩ := hs (G.identity.left y)
  refine ⟨x,?_⟩
  rw [Functor.map_comp]
  change ((BigFppfOver.toScheme C S H.base).map a ≫ G.target.left) x = y
  rw [hx, ← Scheme.Hom.comp_apply, ← Over.comp_left, G.target_identity]
  rfl

end NcCubic.Paper.StackQuotient.Slice
