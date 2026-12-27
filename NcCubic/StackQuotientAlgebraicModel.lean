/- A packaged algebraic model for simultaneous statements on a
morphism and its 2-fibres. The model is not fixed in advance. -/
module
public import NcCubic.StackQuotientFiniteModel
public import NcCubic.PolarRelativeAlgebraicSquare
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalenceUniverses

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Stack Stacks.Groupoids
open RelativeFibre.Descent
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S} (H : Suitable C G)

structure AlgebraicModel where
  data : Model H.quotient
  algebraic : IsAlgebraicStack.{0,0} C S H.base data.small

theorem Suitable.hasModel_iff : H.HasModel ↔ Nonempty (AlgebraicModel H) := by
  constructor
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨⟨⟨X.val.val,e.symm,X.val.property,H.fibred⟩,X.property⟩⟩
  · rintro ⟨x⟩
    exact ⟨x.data.algebraic x.algebraic, ⟨x.data.equiv.symm⟩⟩

theorem Suitable.model_exists (h : H.FiniteTypeDM) : Nonempty (AlgebraicModel H) :=
  H.hasModel_iff.mp h.2.1

namespace AlgebraicModel
variable {H} (x : AlgebraicModel H)

abbrev obj := x.data.algebraic x.algebraic

theorem finiteType (h : H.FiniteModels) :
    AlgebraicStacks.IsFiniteType C S H.base (structureMorphism C S H.base x.obj) :=
  h x.obj x.data.equiv.symm

theorem dm (h : H.DM) : IsDeligneMumfordStackUniv.{0,0} C S H.base x.data.small :=
  isDeligneMumfordStackUniv_of_equivalenceOver C S H.base
    (𝒳 := H.quotient) (𝒴 := x.data.small) x.data.equiv.symm h

end AlgebraicModel
end NcCubic.Paper.StackQuotient
