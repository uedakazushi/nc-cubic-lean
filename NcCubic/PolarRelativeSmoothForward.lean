/- A relatively smooth surjective atlas stays so after passing to
an equivalent category over the base. -/
module
public import NcCubic.PolarRelativeReindex
public import NcCubic.StackQuotientTransport
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyInvariance

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {X Y W : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (a : W ⟶ X) (e : BasedCategory.Equivalence X.val Y.val)

abbrev forward : X ⟶ Y := Bicategory.InducedBicategory.mkHom e.functor

theorem smooth_forward (ha : IsRelativelySmooth C S hS a) :
    IsRelativelySmooth C S hS (a ≫ forward (Y := Y) e) := by
  have : e.inverse.toFunctor.IsEquivalence := e.equiv.isEquivalence_inverse
  have : (BasedFunctor.id W.val).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 W.val.obj).IsEquivalence
  exact isRelativelySmooth_of_equivalences C S hS _ a (BasedFunctor.id W.val) e.inverse
    (leftIso a.hom e.unitIso.symm) ha

theorem surjective_forward
    (ha : Function.Surjective (Stack.pointsMap C S hS _ W.property X.property a.hom)) :
    Function.Surjective (Stack.pointsMap C S hS _ W.property Y.property
      (a ≫ forward (Y := Y) e).hom) := by
  intro z
  obtain ⟨x,rfl⟩ := (StackQuotient.Tests.equiv X.property Y.property e).surjective z
  obtain ⟨y,rfl⟩ := ha x
  exact ⟨y,(Stack.pointsMap_comp C S hS W.val W.property X.property Y.property
    a.hom e.functor y).symm⟩

end NcCubic.Paper.RelativeFibre.Descent
