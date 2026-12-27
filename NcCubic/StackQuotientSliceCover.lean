/- A local slice with an étale family of lifts gives an étale
surjective reach map on the site, even if the original family of
lifts into the relation space was not itself surjective. -/
module
public import NcCubic.StackQuotientSliceEtale
public import NcCubic.StackQuotientSliceSite

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
open Space (siteToOver)
variable {C : BigFppfSite.{0}} (H : Suitable C G)

theorem cover_of_local (ht : Smooth G.target.left) {Z P : Scheme.{0}}
    (ι : Z ⟶ G.objects.left) (hZ : C.Contains Z)
    (hslice : ∀ (D : Scheme.{0}) (a : D ⟶ G.arrows.left) (b : D ⟶ Z),
      IsPullback a b G.source.left ι →
      ∃ p : P ⟶ D, Etale p ∧ Etale (p ≫ a ≫ G.target.left) ∧
        Function.Surjective (p ≫ b).base ∧
        ∀ e : G.arrows.left, ∃ x : P, (p ≫ a ≫ G.target.left) x = G.target.left e) :
    Nonempty (Cover H) := by
  let Z' := Space.schemeSiteObject C H.base (X := Over.mk (ι ≫ G.objects.hom)) hZ
  let i : Z' ⟶ H.objectSite := Over.homMk (ObjectProperty.homMk ι) rfl
  let a := pullback.fst (source H) i
  let b := pullback.snd (source H) i
  have hx : IsPullback a b (source H) i := IsPullback.of_hasPullback _ _
  let F := siteToOver C H.base
  let D := F.obj (pullback (source H) i)
  have hy : IsPullback (F.map a) (F.map b) G.source (F.map i) := over_square H hx
  have hs : IsPullback (F.map a).left (F.map b).left G.source.left ι :=
    hy.map (Over.forget S)
  obtain ⟨p,hp,hf,hb,he⟩ := hslice D.left (F.map a).left (F.map b).left hs
  let P' : Over S := Over.mk (p ≫ D.hom)
  let u : P' ⟶ D := Over.homMk p rfl
  refine ⟨⟨Z',i,_,a,b,hx,?_,covers H a ?_⟩⟩
  · rw [Functor.map_comp]
    exact etale hy ht u hp hf hb
  · intro e
    obtain ⟨x,ex⟩ := he e
    exact ⟨p x,ex⟩

end NcCubic.Paper.StackQuotient.Slice
