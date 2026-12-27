/- Restriction of an étale slice along a source-cartesian map of
groupoid schemes. The reach morphism is the ordinary base change of
the original étale surjection. No new enlargement of the site is needed. -/
module
public import NcCubic.StackQuotientSliceSite
public import NcCubic.StackQuotientOrbit
public import NcCubic.PolarRelativeCartesian

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open Space (schemeSiteMap siteToOver)
open StackQuotient StackQuotient.Slice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem change_square {A : Type*} [Category* A]
    {R T X Y D Z D' Z' : A} {r : R ⟶ T} {f : R ⟶ X} {g : T ⟶ Y} {q : X ⟶ Y}
    {a : D ⟶ T} {b : D ⟶ Z} {i : Z ⟶ Y}
    {k : D' ⟶ D} {t : D' ⟶ R} {l : Z' ⟶ Z} {j : Z' ⟶ X}
    (h : IsPullback r f g q) (u : IsPullback a b g i)
    (v : IsPullback k t a r) (w : IsPullback l j i q) :
    ∃ m : D' ⟶ Z', IsPullback t m f j := by
  have h₀ := v.paste_vert h
  rw [u.w] at h₀
  have hh : (k ≫ b) ≫ i = (t ≫ f) ≫ q := (Category.assoc _ _ _).trans h₀.w
  let m := w.lift (k ≫ b) (t ≫ f) hh
  have hm : m ≫ l = k ≫ b := w.lift_fst _ _ _
  have hn : m ≫ j = t ≫ f := w.lift_snd _ _ _
  refine ⟨m,IsPullback.of_right ?_ hn.symm h⟩
  have hp : IsPullback k m b l := IsPullback.of_bot (by rw [hn]; exact h₀) hm.symm w
  rw [← v.w,← w.w]
  exact hp.paste_horiz u

variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G H : GroupoidScheme S}
  (v : Suitable C G) (w : Suitable C H) (f : G.Hom H)
  (hs : IsPullback f.mapArrows.left G.source.left H.source.left f.mapObjects.left)

include hs in
theorem target_square :
    IsPullback f.mapArrows.left G.target.left H.target.left f.mapObjects.left := by
  have := groupoidInverse_left_isIso G
  have := groupoidInverse_left_isIso H
  have hi : IsPullback f.mapArrows.left G.inverse.left H.inverse.left f.mapArrows.left := by
    apply IsPullback.of_vert_isIso
    exact ⟨congrArg Over.Hom.left (groupoidHom_map_inverse f)⟩
  rw [← G.source_inverse,← H.source_inverse,Over.comp_left,Over.comp_left]
  exact hi.paste_vert hs

include hs in
theorem exists_slice (u : Cover w) : Nonempty (Cover v) := by
  let r := schemeSiteMap C v.base v.arrows w.arrows f.mapArrows
  let q := schemeSiteMap C v.base v.objects w.objects f.mapObjects
  have h : IsPullback r (source v) (source w) q := by
    apply IsPullback.of_map_of_faithful (siteToOver C v.base)
    apply IsPullback.of_map_of_faithful (Over.forget S)
    exact hs
  have t : IsPullback r (Slice.target v) (Slice.target w) q := by
    apply IsPullback.of_map_of_faithful (siteToOver C v.base)
    apply IsPullback.of_map_of_faithful (Over.forget S)
    exact target_square f hs
  let k := IsPullback.of_hasPullback u.a r
  let l := IsPullback.of_hasPullback u.ι q
  obtain ⟨m,hm⟩ := change_square h u.cartesian k l
  have ht := (k.paste_vert t).map (BigFppfOver.toScheme C S v.base)
  exact ⟨⟨_,_,_,_,m,hm,MorphismProperty.of_isPullback (P := @Etale) ht u.etale,
    MorphismProperty.of_isPullback (P := @Surjective) ht u.surjective⟩⟩

end NcCubic.Paper.RelativePGL.Stratum
