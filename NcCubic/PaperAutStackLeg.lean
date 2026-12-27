/- Affineness and finite type on arbitrary algebraic models of a
morphism. In particular one may use the very same maps and models
as in the two fibre squares. -/
module
public import NcCubic.PaperAutStackRelative
public import NcCubic.PolarRelativeAlgebraicSquare
public import NcCubic.PolarRelativeReindex
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalenceUniverses

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

namespace NcCubic.Paper.AutStack.AffineOfFiniteType

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v w v' w' t

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {X Y : CatFiberedInGroupoids.{u, v, u + 1, w} (BigFppfOver C S hS)} {f : X ⟶ Y}
  (h : AffineOfFiniteType C S hS f)

include h

theorem transfer {X' Y' : CatFiberedInGroupoids.{u, v', u + 1, w'} (BigFppfOver C S hS)}
    (g : X' ⟶ Y') (a : BasedCategory.Equivalence X'.val X.val)
    (b : BasedCategory.Equivalence Y'.val Y.val)
    (e : a.functor.comp f.hom ≅ g.hom.comp b.functor) :
    AffineOfFiniteType C S hS g := by
  have : a.functor.toFunctor.IsEquivalence := a.equiv.isEquivalence_functor
  have : b.functor.toFunctor.IsEquivalence := b.equiv.isEquivalence_functor
  exact ⟨(isRepresentableByAlgebraicSpaces_iff_of_equivalences C S hS
    g.hom f.hom a.functor b.functor e).mp h.representable,
    relativeProperty_of_equivalences C S hS (fun _ _ k => Space.IsAffineHom C S hS k.hom)
      g.hom f.hom a.functor b.functor e h.affine,
    relativeProperty_of_equivalences C S hS (fun _ _ k => Space.IsLocallyOfFiniteType C S hS k.hom)
      g.hom f.hom a.functor b.functor e h.locallyFiniteType⟩

/-- Both stack properties for any choice of algebraic models and any
representative of the 1-morphism fitting the comparison square. -/
theorem algebraic {𝒳 𝒴 : AlgebraicStacks.{u, t} C S hS}
    (g : 𝒳 ⟶ 𝒴) (a : BasedCategory.Equivalence 𝒳.val.val X.val)
    (b : BasedCategory.Equivalence 𝒴.val.val Y.val)
    (e : a.functor.comp f.hom ≅ g.hom.hom.comp b.functor) :
    AlgebraicStacks.IsAffineHom C S hS g ∧ AlgebraicStacks.IsFiniteType C S hS g := by
  have ht := h.transfer g.hom a b e
  have ha : AlgebraicStacks.IsAffineHom C S hS g := ⟨ht.representable, ht.affine⟩
  exact ⟨ha, finiteType_of_affine_tests C S hS g ha ht.locallyFiniteType⟩

end NcCubic.Paper.AutStack.AffineOfFiniteType

namespace NcCubic.Paper.AutStack
open RelativeFibre
open RelativeFibre.Descent (Model)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS} {G H : GroupoidInAlgebraicSpaces C S hS B}

theorem affine_finite_stackLeg (φ : GroupoidInAlgebraicSpaces.Hom G H)
    (h : AffineOfFiniteType C S hS (quotientHom φ))
    (a : Model (quotientStack G)) (b : Model (quotientStack H))
    (ha : IsAlgebraicStack.{0,0} C S hS a.small) (hb : IsAlgebraicStack.{0,0} C S hS b.small) :
    AlgebraicStacks.IsAffineHom C S hS (a.stackLeg b (quotientStackMap φ) ha hb) ∧
      AlgebraicStacks.IsFiniteType C S hS (a.stackLeg b (quotientStackMap φ) ha hb) :=
  h.algebraic (a.stackLeg b (quotientStackMap φ) ha hb) a.equivBased b.equivBased
    (modelsSquare (X := a.algebraic ha) (Y := b.algebraic hb) φ a.equivBased b.equivBased)

end NcCubic.Paper.AutStack
