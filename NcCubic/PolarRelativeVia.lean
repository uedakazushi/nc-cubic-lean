/- Replacing either model by a specified equivalent one composes
the corresponding functor with the given comparison. -/
module
public import NcCubic.PolarRelativeModelAtlas
public import NcCubic.StackQuotientSchemeAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.ObjectMorphismFactor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open StackQuotient.Charts (elements fromScheme via)
set_option maxHeartbeats 110000

namespace Model
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {X Y : BasedCategory.{1,1} (BigFppfOver C S hS)}
    {U V : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (a : Model X) (b : Model Y)
    (e : StacksRepresentableCFG.EquivalenceOver U.val.p a.small.p)
    (d : StacksRepresentableCFG.EquivalenceOver V.val.p b.small.p)

def replace : Model X where
  small := U.val
  equiv := e.trans a.equiv
  src := U.property
  tgt := a.tgt

theorem replace_mor (f : X ⥤ᵇ Y) :
    (a.replace (U := U) e).mor b f =
      via (Y := U) e.toBasedEquivalence (a.mor b f) := rfl

def conjugate (f : a.cfg ⟶ b.cfg) : U ⟶ V :=
  Bicategory.InducedBicategory.mkHom
    (e.toBasedEquivalence.functor.comp (f.hom.comp d.toBasedEquivalence.inverse))

theorem replace_both (f : X ⥤ᵇ Y) :
    (a.replace (U := U) e).mor (b.replace (U := V) d) f =
      conjugate (U := U) (V := V) a b e d (a.mor b f) := rfl

end Model

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}

theorem postcompose_slice {T R : BigFppfOver C S hS} (k : T ⟶ R) :
    Bicategory.InducedBicategory.mkHom (X := schemeFibredCategory C S hS T)
      (Y := schemeFibredCategory C S hS R) ((elements T).functor.comp
        ((associatedMap C S hS (yoneda.map k)).1.hom.comp (elements R).inverse)) =
      schemeFibredCategoryMap C S hS k := rfl

end NcCubic.Paper.RelativeFibre.Descent
