/- The fppf stackification of the pointwise groupoid on a site
containing the schemes of objects, arrows and composable pairs. -/
module
public import NcCubic.StackQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStack
public import StacksFrontier.AlgebraicGeometry.Stacks.Points
public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordStack

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Suitable
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Stack

variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (h : Suitable C G)

abbrev quotient := quotientStack h.realization

theorem descent : h.quotient.p.IsStack (BigFppfOver.topology C S h.base) :=
  isStack_quotientStack h.realization

theorem fibred : h.quotient.p.IsFiberedInGroupoids :=
  isFiberedInGroupoids_quotientStack h.realization

theorem stackInGroupoids :
    h.quotient.p.IsStackInGroupoids.{0} (BigFppfOver.topology C S h.base) :=
  isStackInGroupoids_quotientStack h.realization

abbrev points := Stack.points C S h.base h.quotient h.fibred

def Algebraic : Prop := IsAlgebraicStack.{0,0} C S h.base h.quotient
def DM : Prop := IsDeligneMumfordStackUniv.{0,0} C S h.base h.quotient

theorem DM.algebraic {h : Suitable C G} (hd : h.DM) : h.Algebraic := hd.1

end NcCubic.Paper.StackQuotient.Suitable
