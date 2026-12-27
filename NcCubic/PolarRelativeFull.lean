/- A test-scheme criterion for a full subgroupoid of an action
groupoid. This records every arrow between objects in the source, over
arbitrary base schemes. -/
module
public import NcCubic.PolarRelativeCartesian

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory Stacks.Groupoids

def endpoints (X : GroupoidScheme Base) : X.arrows ⟶ X.objects ⊗ X.objects :=
  lift X.source X.target

def both {U V : Over Base} (f : U ⟶ V) : U ⊗ U ⟶ V ⊗ V :=
  lift (fst U U ≫ f) (snd U U ≫ f)

def FullyFaithful {X Y : GroupoidScheme Base} (f : X.Hom Y) : Prop :=
  IsPullback f.mapArrows (endpoints X) (endpoints Y) (both f.mapObjects)

theorem full_of_lifts {G H U V : Over Base} [GrpObj G] [GrpObj H]
    {a : PointAction G U} {b : PointAction H V} (f : PointAction.Map a b)
    (hm : Mono f.group)
    (h : ∀ {T : Over Base} (g : T ⟶ H) (x y : T ⟶ U),
      b.act g (x ≫ f.objects) = y ≫ f.objects →
        ∃ k : T ⟶ G, k ≫ f.group = g ∧ a.act k x = y) :
    FullyFaithful f.hom := by
  change IsPullback f.arrows (lift (snd G U) a.target) (lift (snd H V) b.target) (both f.objects)
  apply IsPullback.mk'
  · rw [both,comp_lift,comp_lift,f.source,f.target,lift_fst_assoc,lift_snd_assoc]
  · intro T x y e e'
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono f.group).mp
      rw [Category.assoc,Category.assoc,← f.first,← Category.assoc,← Category.assoc,e]
    · rw [← lift_fst (snd G U) a.target,← Category.assoc,e',Category.assoc]
  intro T z r e
  have hs := congrArg (· ≫ fst V V) e
  have ht := congrArg (· ≫ snd V V) e
  rw [Category.assoc,lift_fst,Category.assoc,both,lift_fst,← Category.assoc] at hs
  rw [Category.assoc,lift_snd,Category.assoc,both,lift_snd,← Category.assoc,
    b.target_apply,hs] at ht
  obtain ⟨k,hk,he⟩ := h _ _ _ ht
  refine ⟨lift k (r ≫ fst U U),?_,?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,f.first,lift_fst_assoc,hk]
    · rw [Category.assoc,f.source,lift_snd_assoc,hs]
  · rw [comp_lift,lift_snd,a.target_lift,he,← comp_lift,lift_fst_snd,Category.comp_id]

end NcCubic.Paper.RelativeFibre
