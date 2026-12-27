/- Reduced induced strata commute with smooth base change.
Factoring first over the reduced pullback also proves the universal
property on arbitrary test schemes. -/
module
public import NcCubic.PaperRelativePGLReduced
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit
variable {X Y : Over Base} (S : Set X.left) (h : IsLocallyClosed S) (p : Y ⟶ X)

abbrev preimage := obj (X := Y) (p.left ⁻¹' S) (h.preimage p.left.continuous)
abbrev preIncl := incl (X := Y) (p.left ⁻¹' S) (h.preimage p.left.continuous)

theorem range_comp : Set.range (preIncl S h p ≫ p).left ⊆ S := by
  rintro _ ⟨t,rfl⟩
  exact (range_incl (X := Y) (p.left ⁻¹' S) _).le ⟨t,rfl⟩

def change : preimage S h p ⟶ obj S h := lift S h _ (range_comp S h p)

theorem change_incl : change S h p ≫ incl S h = preIncl S h p ≫ p :=
  lift_incl S h _ (range_comp S h p)

theorem change_pullback (hs : Smooth p.left) :
    IsPullback (preIncl S h p) (change S h p) p (incl S h) := by
  let q := pullback.fst p (incl S h)
  let r := pullback.snd p (incl S h)
  have hp : IsPullback q.left r.left p.left (incl S h).left :=
    (IsPullback.of_hasPullback p (incl S h)).map (Over.forget Base)
  have : Smooth r.left := MorphismProperty.of_isPullback (P := @Smooth) hp hs
  have : IsReduced (pullback p (incl S h)).left := isReduced_of_smooth r.left
  have hr : Set.range q.left ⊆ p.left ⁻¹' S := by
    rintro _ ⟨t,rfl⟩
    change p.left (q.left t) ∈ S
    rw [← Scheme.Hom.comp_apply,hp.w,Scheme.Hom.comp_apply]
    exact (range_incl S h).le ⟨_,rfl⟩
  obtain ⟨u,hu,-⟩ := exists_lift (X := Y) _ (h.preimage p.left.continuous) q hr
  have hv : u ≫ change S h p = r := by
    apply (cancel_mono (incl S h)).mp
    rw [Category.assoc,change_incl,← Category.assoc,hu]
    exact pullback.condition
  apply IsPullback.mk' (change_incl S h p).symm
  · exact fun _ _ _ e _ => (cancel_mono _).mp e
  intro T x y e
  exact ⟨pullback.lift x y e ≫ u,by rw [Category.assoc,hu]; exact pullback.lift_fst _ _ _,
    by rw [Category.assoc,hv]; exact pullback.lift_snd _ _ _⟩

theorem scheme_pullback (hs : Smooth p.left) :
    IsPullback (preIncl S h p).left (change S h p).left p.left (incl S h).left :=
  (change_pullback S h p hs).map (Over.forget Base)

end NcCubic.Paper.RelativePGL.Stratum
