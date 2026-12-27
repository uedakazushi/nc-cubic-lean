/- Isotropy at any field-valued object of a presentation.
The source-target relation is unramified, so its fibre over a field
is étale. Quasi-compactness makes that fibre finite. -/
module
public import NcCubic.PolarRelativeFull
public import NcCubic.PaperRelativeSchemeFinite
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Geometric
variable {T : Over Base} (G : GroupoidScheme Base) (x : T ⟶ G.objects)

abbrev isotropy := pullback (endpoints G) (lift x x)
abbrev arrow : isotropy G x ⟶ G.arrows := pullback.fst _ _
abbrev projection : isotropy G x ⟶ T := pullback.snd _ _

theorem square : IsPullback (arrow G x).left (projection G x).left
    (endpoints G).left (lift x x).left :=
  (IsPullback.of_hasPullback (endpoints G) (lift x x)).map (Over.forget Base)

theorem relation_finite_type (h : FiniteBase G.arrows) :
    LocallyOfFiniteType (endpoints G).left ∧ QuasiCompact (endpoints G).left := by
  obtain ⟨hl,hq⟩ := h
  have : AlgebraicGeometry.IsNoetherian G.arrows.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian G.arrows.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace G.arrows.hom }
  refine ⟨?_,inferInstance⟩
  have : LocallyOfFiniteType ((endpoints G).left ≫ (G.objects ⊗ G.objects).hom) := by
    rw [Over.w]
    exact hl
  exact locallyOfFiniteType_of_comp _ (G.objects ⊗ G.objects).hom

theorem finite_etale [Subsingleton T.left] [IsIntegral T.left] [IsLocallyArtinian T.left]
    (ha : FiniteBase G.arrows) (hu : FormallyUnramified (endpoints G).left) :
    IsFinite (projection G x).left ∧ Etale (projection G x).left := by
  obtain ⟨hl,hq⟩ := relation_finite_type G ha
  have := MorphismProperty.of_isPullback (P := @QuasiCompact) (square G x) hq
  have := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (square G x) hl
  have := MorphismProperty.of_isPullback (P := @FormallyUnramified) (square G x) hu
  have he := Etale.of_formallyUnramified_of_flat (projection G x).left
  exact ⟨IsFinite.of_locallyQuasiFinite _,he⟩

end Geometric
end NcCubic.Paper.RelativeFibre
