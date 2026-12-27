/- Change of models in a 2-fibre product. This includes replacing
the quotient stacks by their small models and a represented stack
by the unlifted fibred category of its sheaf. -/
module
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverMapCorners
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
public import NcCubic.PolarRelativeMap

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open StacksRepresentableCFG
variable {C : Type 1} [Category.{0} C] {X Y Z W : BasedCategory.{1,1} C}

structure Model (X : BasedCategory.{1,1} C) where
  small : BasedCategory.{0,1} C
  equiv : StacksRepresentableCFG.EquivalenceOver small.p X.p
  src : small.p.IsFiberedInGroupoids
  tgt : X.p.IsFiberedInGroupoids

namespace Model

variable (a : Model X) (b : Model Y) (c : Model Z) (d : Model W)
    (f : X ⥤ᵇ Z) (g : Y ⥤ᵇ Z)

def leg : a.small ⥤ᵇ c.small where
  toFunctor := a.equiv.hom.functor ⋙ f.toFunctor ⋙ c.equiv.inv.functor
  w := by rw [Functor.assoc,Functor.assoc,c.equiv.inv.w,f.w,a.equiv.hom.w]

def cell :
    (a.leg c f).toFunctor ⋙ c.equiv.hom.functor ≅ a.equiv.hom.functor ⋙ f.toFunctor :=
  CategoryTheory.Functor.isoWhiskerLeft (a.equiv.hom.functor ⋙ f.toFunctor) c.equiv.counitIso

theorem vertical (x : a.small.obj) :
    Z.p.IsHomLift (𝟙 (Z.p.obj (c.equiv.hom.functor.obj ((a.leg c f).obj x))))
      ((a.cell c f).hom.app x) := by
  have h := c.equiv.isHomLift_counitIso_hom_app (f.obj (a.equiv.hom.functor.obj x))
  have he : Z.p.obj (c.equiv.hom.functor.obj ((a.leg c f).obj x)) =
      Z.p.obj (f.obj (a.equiv.hom.functor.obj x)) :=
    (Functor.congr_obj c.equiv.hom.w _).trans (Functor.congr_obj c.equiv.inv.w _)
  rw [he]
  exact h

abbrev smallProduct : BasedCategory.{0,1} C :=
  BasedCategory.ofFunctor (structureFunctor a.small.p b.small.p c.small.p
    (a.leg c f).toFunctor (b.leg c g).toFunctor)

def productEquiv :
    StacksRepresentableCFG.EquivalenceOver (smallProduct a b c f g).p (product f g).p :=
  equivalenceOverOfIsEquivalence
    (TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _ a.src b.src c.src
      (a.leg c f).w (b.leg c g).w) (fibred_product f g a.tgt c.tgt b.tgt)
    _ rfl (isEquivalence_mapCorners a.equiv b.equiv c.equiv f.w g.w
      (a.cell c f) (b.cell c g) (a.vertical c f) (b.vertical c g))

theorem transfer (e : W ⥤ᵇ product f g)
    (h : CategoryTheory.Functor.IsEquivalenceOver W.p (product f g).p e.toFunctor) :
    Nonempty (StacksRepresentableCFG.EquivalenceOver d.small.p (smallProduct a b c f g).p) :=
  ⟨(d.equiv.trans (StacksRepresentableCFG.EquivalenceOver.ofFunctorIsEquivalenceOver e.w h)).trans
    (productEquiv a b c f g).symm⟩

end Model
end NcCubic.Paper.RelativeFibre.Descent
