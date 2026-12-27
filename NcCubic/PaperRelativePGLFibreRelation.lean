/- Two points over the same projective point belong to the same
weighted orbit. The pullback argument also handles nonclosed points
and the possible difference between their residue fields. -/
module
public import NcCubic.PaperRelativePGLFull
public import NcCubic.PaperRelativeSchemeAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme StackQuotient
open CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}

theorem Framing.same_orbit (D : Framing a p) {x y : U.left}
    (he : p.left x = p.left y) : proj a.groupoid x = proj a.groupoid y := by
  let r := pullback.fst p p
  let s := pullback.snd p p
  have hp : IsPullback r.left s.left p.left p.left :=
    (IsPullback.of_hasPullback p p).map (Over.forget Base)
  obtain ⟨t,hx,hy⟩ := Scheme.exists_preimage_of_isPullback hp x y he
  obtain ⟨g,-,hg⟩ := D.full 1 r s ((D.one _).trans pullback.condition)
  apply (proj_eq _ _ _).mpr
  refine ⟨(lift g r).left t,?_,?_⟩
  · change (snd (RelativeGroup.object N) U).left ((lift g r).left t) = _
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,lift_snd,hx]
  · change a.target.left ((lift g r).left t) = _
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,a.target_lift,hg,hy]

variable (hN : 0 < N)

def frameProjection : Relative.total N → (Pairs N).left :=
  (pairMap hN).left ∘ (space hN).symm

theorem orbit_of_same_class {x y : Relative.total N}
    (he : frameProjection hN x = frameProjection hN y) :
    RelativeScheme.quotient hN x = RelativeScheme.quotient hN y :=
  (pairFraming hN).same_orbit he

theorem nonzero_projection :
    frameProjection hN ⁻¹' (frameProjection hN '' Relative.nonzero N) = Relative.nonzero N := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y,hy,h⟩
  rw [← nonzero_quotient hN]
  exact ⟨y,hy,orbit_of_same_class hN h⟩

end NcCubic.Paper.RelativePGL
