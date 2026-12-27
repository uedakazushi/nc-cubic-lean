/- Changing a chart from the category of elements to the actual
slice of the site. Both representability and relative properties
are invariant under this equivalence. -/
module
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}

section
variable {Y U X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (d : BasedCategory.Equivalence Y.val U.val) (f : U ⟶ X)

def via : Y ⟶ X := Bicategory.InducedBicategory.mkHom (d.functor.comp f.hom)

theorem via_representable (ha : Stack.IsRepresentableByAlgebraicSpaces C S hS f.hom) :
    Stack.IsRepresentableByAlgebraicSpaces C S hS (via d f).hom := by
  have : d.functor.toFunctor.IsEquivalence := d.equiv.isEquivalence_functor
  have : (BasedFunctor.id X.val).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 X.val.obj).IsEquivalence
  exact (isRepresentableByAlgebraicSpaces_iff_of_equivalences C S hS
    (𝒳' := Y) (𝒳 := U) (𝒴' := X) (𝒴 := X) (via d f).hom
    f.hom d.functor (BasedFunctor.id X.val) (Iso.refl _)).mp ha

theorem via_property (P : MorphismProperty (AlgebraicSpaces C S hS))
    (ha : RelativeProperty C S hS P f) :
    RelativeProperty C S hS P (via d f) := by
  have : d.functor.toFunctor.IsEquivalence := d.equiv.isEquivalence_functor
  have : (BasedFunctor.id X.val).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 X.val.obj).IsEquivalence
  exact relativeProperty_of_equivalences C S hS
    (𝒳' := Y) (𝒳 := U) (𝒴' := X) (𝒴 := X) P (via d f).hom
    f.hom d.functor (BasedFunctor.id X.val) (Iso.refl _) ha
end

variable (T : BigFppfOver C S hS)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S hS)}
    (a : fibredCategory C S hS (yoneda.obj T) ⟶ X)

def elements : BasedCategory.Equivalence (schemeFibredCategory C S hS T).val
    (fibredCategory C S hS (yoneda.obj T)).val :=
  (PresheafOfCategories.sliceElementsEquivalenceOver T).toBasedEquivalence

abbrev fromScheme := via (elements T) a

theorem fromScheme_representable
    (ha : Stack.IsRepresentableByAlgebraicSpaces C S hS a.hom) :
    Stack.IsRepresentableByAlgebraicSpaces C S hS (fromScheme T a).hom :=
  via_representable (elements T) a ha

theorem fromScheme_property (P : MorphismProperty (AlgebraicSpaces C S hS))
    (ha : RelativeProperty C S hS P a) :
    RelativeProperty C S hS P (fromScheme T a) :=
  via_property (elements T) a P ha

end NcCubic.Paper.StackQuotient.Charts
