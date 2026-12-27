/- A restricted presentation is of finite type and lives on the
same big fppf site as the original presentation. -/
module
public import NcCubic.PaperRelativePGLReducedAction
public import NcCubic.PaperRelativeSchemeFinite
public import StacksFrontier.AlgebraicGeometry.Size.Monomorphism
public import StacksFrontier.AlgebraicGeometry.Size.Cutoff

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme StackQuotient
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G X : Over Base} [GrpObj G] {a : PointAction G X}
  (S : Set X.left) (h : IsLocallyClosed S)
  (hs : Smooth G.hom) (ht : Stable S a)
set_option backward.isDefEq.respectTransparency false

theorem finite (hf : FiniteBase X) : FiniteBase (obj S h) := by
  obtain ⟨hl,hq⟩ := hf
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  have : TopologicalSpace.NoetherianSpace (obj S h).left :=
    (incl S h).left.isEmbedding.isInducing.noetherianSpace
  exact ⟨locallyFinite S h,inferInstance⟩

theorem suitable {C : BigFppfSite.{0}} (u : Suitable C a.groupoid) :
    Suitable C (action S h a hs ht).groupoid := by
  let B := (action S h a hs ht).groupoid
  let f := (embedding S h a hs ht).hom
  have : IsImmersion f.mapArrows.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (square S h a hs ht).flip
      (inferInstanceAs (IsImmersion (incl S h).left))
  have ho : C.Contains B.objects.left :=
    Scheme.size_lt_of_mono_of_isStrongPrelimit C.cutoff_isStrongPrelimit (incl S h).left u.objects
  have ha : C.Contains B.arrows.left :=
    Scheme.size_lt_of_mono_of_isStrongPrelimit C.cutoff_isStrongPrelimit f.mapArrows.left u.arrows
  refine ⟨u.base,ho,ha,?_,u.terminal⟩
  have hp : IsPullback (pullback.fst B.source B.target).left
      (pullback.snd B.source B.target).left B.source.left B.target.left :=
    (IsPullback.of_hasPullback B.source B.target).map (Over.forget Base)
  exact Scheme.size_lt_of_mono_of_isStrongPrelimit C.cutoff_isStrongPrelimit hp.isoPullback.hom
    (Scheme.size_pullback_lt _ _ ha ha)

end NcCubic.Paper.RelativePGL.Stratum
