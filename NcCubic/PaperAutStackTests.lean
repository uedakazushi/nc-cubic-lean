/- A theorem about the original stackifications, in universes allowing
large hom types. The three hypotheses give an affine morphism of finite
type of schemes representing the base change at each scheme-valued object.
The representing scheme works over the entire test scheme. -/
module
public import NcCubic.PaperAutStackScheme
public import NcCubic.PaperAutStackSite

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v w

structure AffineOfFiniteType (C : BigFppfSite.{u}) (S : Scheme.{u}) (hS : C.Contains S)
    {X Y : CatFiberedInGroupoids.{u, v, u + 1, w} (BigFppfOver C S hS)} (f : X ⟶ Y) : Prop where
  representable : Stack.IsRepresentableByAlgebraicSpaces C S hS f.hom
  affine : Stack.IsAffineHom C S hS f
  locallyFiniteType : RelativeProperty C S hS
    (fun _ _ g => Space.IsLocallyOfFiniteType C S hS g.hom) f

namespace AffineOfFiniteType

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {X Y : CatFiberedInGroupoids.{u, v, u + 1, w} (BigFppfOver C S hS)} {f : X ⟶ Y}
  (h : AffineOfFiniteType C S hS f)

include h

theorem schemes :
    Stacks.RepresentableMorphism.IsRepresentableMorphism X.val.p Y.val.p f.hom.toFunctor :=
  representableScheme C S hS f h.representable h.affine

theorem test (T : BigFppfOver C S hS) (G : Over T ⥤ Y.val.obj)
    (hG : G ⋙ Y.val.p = Over.forget T) :
    ∃ W : Over T, AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme C S hS).map W.hom) ∧
      LocallyOfFiniteType ((BigFppfOver.toScheme C S hS).map W.hom) ∧
      QuasiCompact ((BigFppfOver.toScheme C S hS).map W.hom) ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (TwoFibreProductOver.fst (Over.forget T) X.val.p Y.val.p G f.hom.toFunctor)
        (Over.forget W)) := by
  obtain ⟨W, hf, e, ht⟩ := affineSchemeWithTests C S hS f h.representable h.affine T G hG
  exact ⟨W, hf, ht (@LocallyOfFiniteType.{u}) h.locallyFiniteType, inferInstance, e⟩

end AffineOfFiniteType
end NcCubic.Paper.AutStack
