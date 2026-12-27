/- A smooth action preserving a locally closed subset induces an
action on its reduced scheme. The universal action morphism factors
because its source is reduced, so the resulting formulas also hold
on arbitrary nonreduced test schemes. -/
module
public import NcCubic.PaperRelativePGLReduced
public import NcCubic.PaperRelativeSchemePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G X T : Over Base} [GrpObj G] (S : Set X.left) (h : IsLocallyClosed S)
  (a : PointAction G X)

def Stable : Prop := ∀ z : a.groupoid.arrows.left,
    a.groupoid.source.left z ∈ S ↔ a.groupoid.target.left z ∈ S

omit [GrpObj G] in
theorem reduced_product (hs : Smooth G.hom) :
    IsReduced (G ⊗ obj S h).left := by
  have : Smooth (snd G (obj S h)).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (action_square G (obj S h)) hs
  exact isReduced_of_smooth (snd G (obj S h)).left

variable (hs : Smooth G.hom) (ht : Stable S a)

def universal : G ⊗ obj S h ⟶ X :=
  a.act (fst G (obj S h)) (snd G (obj S h) ≫ incl S h)

include ht in
theorem stable_range : Set.range (universal S h a).left ⊆ S := by
  let m := CartesianMonoidalCategory.lift (fst G (obj S h)) (snd G (obj S h) ≫ incl S h)
  have he : m ≫ a.target = universal S h a := a.target_lift _ _
  have he' : m ≫ snd G X = snd G (obj S h) ≫ incl S h := lift_snd _ _
  rintro _ ⟨z,rfl⟩
  rw [← he,Over.comp_left,Scheme.Hom.comp_apply]
  refine (ht (m.left z)).mp ?_
  change (snd G X).left _ ∈ _
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,he',Over.comp_left,Scheme.Hom.comp_apply]
  exact (range_incl S h).le ⟨_,rfl⟩

include hs ht in
theorem action_exists :
    ∃! f : G ⊗ obj S h ⟶ obj S h, f ≫ incl S h = universal S h a := by
  have := reduced_product S h hs
  exact exists_lift S h _ (stable_range S h a ht)

def target : G ⊗ obj S h ⟶ obj S h := (action_exists S h a hs ht).exists.choose

theorem target_incl : target S h a hs ht ≫ incl S h = universal S h a :=
  (action_exists S h a hs ht).exists.choose_spec

theorem equivariant (g : T ⟶ G) (x : T ⟶ obj S h) :
    (CartesianMonoidalCategory.lift g x ≫ target S h a hs ht) ≫ incl S h =
      a.act g (x ≫ incl S h) := by
  rw [Category.assoc,target_incl,universal,a.natural,lift_fst,lift_snd_assoc]

def action : PointAction G (obj S h) where
  act g x := CartesianMonoidalCategory.lift g x ≫ target S h a hs ht
  natural f g x := by rw [← Category.assoc,comp_lift]
  one x := (cancel_mono (incl S h)).mp (by rw [equivariant,PointAction.one])
  mul g k x := (cancel_mono (incl S h)).mp (by rw [equivariant,equivariant,equivariant,a.mul])

def embedding : PointAction.Map (action S h a hs ht) a :=
  PointAction.same _ _ (incl S h) (equivariant S h a hs ht)

theorem square :
    IsPullback (embedding S h a hs ht).hom.mapArrows.left
      (action S h a hs ht).groupoid.source.left a.groupoid.source.left (incl S h).left :=
  same_pullback (embedding S h a hs ht) rfl

theorem arrows_reduced : IsReduced (action S h a hs ht).groupoid.arrows.left :=
  reduced_product S h hs

end NcCubic.Paper.RelativePGL.Stratum
