/- Comparison of a quotient-stack map with the map induced
between algebraic models of the two stacks. -/
module
public import StacksFrontier.CategoryTheory.FiberedCategory.EquivalenceInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

universe u w
variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS} {G H : GroupoidInAlgebraicSpaces C S hS B}
  (φ : GroupoidInAlgebraicSpaces.Hom G H)
  {X Y : AlgebraicStacks.{u,w} C S hS}
  (a : BasedCategory.Equivalence X.val.val (quotientStack G))
  (b : BasedCategory.Equivalence Y.val.val (quotientStack H))

def onModels : X ⟶ Y :=
  Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
    (a.functor.comp ((quotientStackMap φ).comp b.inverse)))

def modelsSquare :
    a.functor.comp (quotientStackMap φ) ≅ (onModels φ a b).hom.hom.comp b.functor := by
  let p := a.functor.comp (quotientStackMap φ)
  refine BasedNatIso.mkNatIso (Functor.isoWhiskerLeft p.toFunctor
    ((BasedNatTrans.forgetful _ _).mapIso b.counitIso.symm)) ?_
  intro x
  have h := b.counitIso.inv.isHomLift' (p.obj x)
  rw [p.w_obj] at h
  exact h

theorem faithful_onModels (hf : (quotientStackMap φ).toFunctor.Faithful) :
    (CatFiberedInGroupoids.homFunctor (onModels φ a b).hom).Faithful := by
  have : a.functor.toFunctor.IsEquivalence := a.equiv.isEquivalence_functor
  have : b.inverse.toFunctor.IsEquivalence := b.equiv.isEquivalence_inverse
  change (a.functor.toFunctor ⋙ (quotientStackMap φ).toFunctor ⋙
    b.inverse.toFunctor).Faithful
  infer_instance

end NcCubic.Paper.RelativeFibre
