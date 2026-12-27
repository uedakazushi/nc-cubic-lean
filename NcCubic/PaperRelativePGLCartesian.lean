/- The projective action groupoid restricts to the weighted
action groupoid over the Zariski cover of generators. -/
module
public import NcCubic.PaperRelativePGLFull
public import NcCubic.PolarRelativeFull

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
open CartesianMonoidalCategory RelativeFibre
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G H U V : Over Base} [GrpObj G] [GrpObj H]

theorem full_of_unique_lifts {a : PointAction G U} {b : PointAction H V}
    (f : PointAction.Map a b)
    (h : ∀ {T : Over Base} (g : T ⟶ H) (x y : T ⟶ U),
      b.act g (x ≫ f.objects) = y ≫ f.objects →
        ∃ k : T ⟶ G, k ≫ f.group = g ∧ a.act k x = y)
    (hu : ∀ {T : Over Base} {g k : T ⟶ G} {x : T ⟶ U},
      g ≫ f.group = k ≫ f.group → a.act g x = a.act k x → g = k) :
    FullyFaithful f.hom := by
  change IsPullback f.arrows (lift (snd G U) a.target) (lift (snd H V) b.target) (both f.objects)
  apply IsPullback.mk'
  · rw [both,comp_lift,comp_lift,f.source,f.target,lift_fst_assoc,lift_snd_assoc]
  · intro T x y e e'
    have hs := congrArg (· ≫ fst U U) e'
    have ht := congrArg (· ≫ snd U U) e'
    rw [Category.assoc,lift_fst,Category.assoc,lift_fst] at hs
    rw [Category.assoc,lift_snd,Category.assoc,lift_snd,a.target_apply,a.target_apply,hs] at ht
    refine CartesianMonoidalCategory.hom_ext _ _ (hu ?_ ht) hs
    rw [Category.assoc,Category.assoc,← f.first,← Category.assoc,← Category.assoc,e]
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

theorem Framing.fullyFaithful {N : ℕ} [NeZero N]
    {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V} (D : Framing a p) :
    FullyFaithful D.comparison.hom :=
  full_of_unique_lifts D.comparison D.full (fun hg hx => D.unique hg hx)

end NcCubic.Paper.RelativePGL
