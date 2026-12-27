/- A test diagram for the reach map of a slice. One need only be
étale near a family of arrows covering the slice at their sources. -/
module
public import NcCubic.StackQuotientSliceSquares
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}

theorem etale_comparison {X Y W T L : Scheme.{0}} {f : X ⟶ Y} {g : W ⟶ Y}
    {a : T ⟶ X} {d : T ⟶ W} (hs : IsPullback a d f g)
    (k : L ⟶ T) (hk : Etale k) :
    Etale (pullback.lift (k ≫ a) (k ≫ d)
      (show (k ≫ a) ≫ f = (k ≫ d) ≫ g by rw [Category.assoc, hs.w, Category.assoc])) := by
  have ee : pullback.lift (k ≫ a) (k ≫ d)
      (show (k ≫ a) ≫ f = (k ≫ d) ≫ g by rw [Category.assoc, hs.w, Category.assoc]) =
      k ≫ hs.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  rw [ee]
  infer_instance

theorem diagram {Z D P : Over S} {ι : Z ⟶ G.objects} {a : D ⟶ G.arrows} {b : D ⟶ Z}
    (h : IsPullback a b G.source ι) (p : P ⟶ D) (hp : Etale p.left)
    (hf : Etale (p ≫ a ≫ G.target).left) (hs : Function.Surjective (p ≫ b).left) :
    ∃ (L : Scheme.{0}) (v : L ⟶ D.left) (j : L ⟶ G.arrows.left)
      (e : v ≫ (a ≫ G.target).left = j ≫ G.target.left),
      Function.Surjective v ∧ Etale j ∧ Etale (pullback.lift v j e) := by
  let f := a ≫ G.target
  let d := pullback.fst G.source f
  let q := pullback.snd G.source f
  have hd : IsPullback d q G.source f := IsPullback.of_hasPullback _ _
  obtain ⟨x,hx,ht⟩ := squares h hd
  let k := pullback.fst q p
  let r := pullback.snd q p
  have hr : IsPullback k r q p := IsPullback.of_hasPullback _ _
  have hk : Etale k.left := MorphismProperty.of_isPullback (P := @Etale)
    (hr.flip.map (Over.forget S)) hp
  have he : Etale (k ≫ d).left := MorphismProperty.of_isPullback (P := @Etale)
    ((hr.paste_horiz hd).flip.map (Over.forget S)) hf
  have hb : IsPullback (k ≫ x).left r.left b.left (p ≫ b).left :=
    (hr.paste_horiz hx).map (Over.forget S)
  have hsurj : Function.Surjective (k ≫ x).left := by
    intro y
    obtain ⟨z,hz⟩ := hs (b.left y)
    obtain ⟨l,hl,-⟩ := Scheme.exists_preimage_of_isPullback hb y z hz.symm
    exact ⟨l,hl⟩
  have ht' : IsPullback x.left d.left f.left G.target.left := ht.map (Over.forget S)
  refine ⟨(pullback q p).left,k.left ≫ x.left,k.left ≫ d.left,?_,hsurj,he,?_⟩
  · rw [Category.assoc,ht'.w,Category.assoc]
  · exact etale_comparison ht' _ hk

end NcCubic.Paper.StackQuotient.Slice
