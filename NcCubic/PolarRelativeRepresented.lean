/- Pointwise inclusion of the object sheaf. If the presentation
has only identity arrows this is an equivalence over the site. -/
module
public import NcCubic.PolarRelativeCasting
public import NcCubic.PolarRelativeEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


abbrev represented (X : GroupoidInAlgebraicSpaces C S hS B) :=
  liftedFibredCategory X.objects

def before (X : GroupoidInAlgebraicSpaces C S hS B) :
    represented X ⥤ᵇ quotientPrestack X where
  toFunctor := (liftedFibredCategoryDown X.objects).toFunctor ⋙
    pointwiseObjectInclusion X ⋙ (quotientPrestackEquivalence X).functor
  w := rfl

theorem represented_fibred (X : GroupoidInAlgebraicSpaces C S hS B) :
    (represented X).p.IsFiberedInGroupoids :=
  isFiberedInGroupoids_uliftHom _ (fibredCategory C S hS X.objects.obj).property

instance faithful_before (X : GroupoidInAlgebraicSpaces C S hS B) :
    (before X).toFunctor.Faithful where
  map_injective {x y a b} e := by
    have := faithful_fibredCategory_projection X.objects.obj
    exact ULift.ext ((fibredCategory C S hS X.objects.obj).val.p.map_injective
      (congrArg (fun f => (quotientPrestack X).p.map f) e))

structure DiscreteArrows (X : GroupoidInAlgebraicSpaces C S hS B) : Prop where
  inj (T : (BigFppfOver C S hS)ᵒᵖ) : Function.Injective (X.source.hom.app T)
  eq (T : (BigFppfOver C S hS)ᵒᵖ) (r : X.arrows.obj.obj T) :
    X.source.hom.app T r = X.target.hom.app T r

theorem full_before (h : DiscreteArrows X) : (before X).toFunctor.Full where
  map_surjective {x y} a := by
    have e := (source_arrow a).symm.trans ((h.eq _ _).trans (target_arrow a))
    let m : x ⟶ y := ⟨⟨underlying a,Discrete.eqToHom e⟩⟩
    refine ⟨m,morphism_ext rfl ?_⟩
    apply h.inj
    exact (source_arrow _).trans (source_arrow _).symm

def before_equiv (h : DiscreteArrows X) :
    CategoryTheory.Functor.IsEquivalenceOver (represented X).p (quotientPrestack X).p
      (before X).toFunctor := by
  have := full_before h
  refine isEquivalenceOver_of_exists_vertical_iso (before X).w ?_
  intro x
  let y : (represented X).obj := ULiftHom.objUp.{1,1} ⟨site x,Discrete.mk (sectionAt x)⟩
  exact ⟨y,rfl,Iso.refl _,IsHomLift.id rfl⟩

theorem equiv_projection (h : DiscreteArrows X) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver (represented X).p (quotientStack X).p
      ((before X).comp (eta X)).toFunctor) :=
  equiv_of_presents (presents_precomp (presents X) _ (represented_fibred X) (before_equiv h))
    (liftedFibredCategory_isStack X.objects)

end NcCubic.Paper.RelativeFibre.Descent
