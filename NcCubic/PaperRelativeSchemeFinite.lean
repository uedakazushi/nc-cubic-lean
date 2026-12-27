/- Finiteness conditions of both action groupoids. -/
module
public import NcCubic.PaperRelativeSchemePresentation
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeGroup Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Family.coeffFintype
variable {N : ℕ} (hN : 0 < N)

def FiniteBase (U : Over Base) := LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom

theorem FiniteBase.of_morphism {X Y : Over Base} {f : X ⟶ Y} (h : FiniteBase Y)
    (hl : LocallyOfFiniteType f.left) (hq : QuasiCompact f.left) : FiniteBase X := by
  obtain ⟨h₁,h₂⟩ := h
  rw [FiniteBase,← Over.w f]
  exact ⟨inferInstance,inferInstance⟩

theorem base_finite : FiniteBase (BaseSpace hN) := by
  have h : LocallyOfFiniteType (CoeffSpace N).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CoefficientRing N))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : TopologicalSpace.NoetherianSpace (CoeffSpace N).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (CoefficientRing N)))
  have ht : TopologicalSpace.NoetherianSpace (BaseSpace hN).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ((smoothOpen hN).1))
  change LocallyOfFiniteType ((smoothOpen hN).ι ≫ (CoeffSpace N).hom) ∧ _
  exact ⟨inferInstance,inferInstance⟩

theorem total_finite : FiniteBase (Total hN) := by
  have := projection_affine hN
  have := projection_finite hN
  exact (base_finite hN).of_morphism (f := projection hN) inferInstance inferInstance

theorem arrows_finite [NeZero N] {U : Over Base} (a : PointAction (object N) U)
    (h : FiniteBase U) : FiniteBase a.groupoid.arrows := by
  obtain ⟨hl,hq⟩ := finite_hom N
  exact h.of_morphism (f := a.groupoid.source)
    (MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (action_square (object N) U) hl)
    (MorphismProperty.of_isPullback (P := @QuasiCompact) (action_square (object N) U) hq)

end NcCubic.Paper.RelativeScheme
