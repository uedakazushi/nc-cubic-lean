/- The second projection over a represented base agrees with the
map of the underlying represented object spaces. -/
module
public import NcCubic.PolarRelativeObjectComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.FunctorialityAuxiliarySpaces
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.TwoFibreProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


theorem post_inverse {C : Type 1} [Category.{0} C] {A X Y : BasedCategory.{1,1} C}
    {i : X ⥤ᵇ Y} (e : CategoryTheory.Functor.IsEquivalenceOver X.p Y.p i.toFunctor)
    {a : A ⥤ᵇ X} {b : A ⥤ᵇ Y} (h : b.toFunctor = a.toFunctor ⋙ i.toFunctor) :
    Nonempty (b.comp (inverse e) ≅ a) := by
  have hb : b = a.comp i := by
    cases b
    cases h
    rfl
  rw [hb]
  refine ⟨BasedNatIso.mkNatIso (isoWhiskerLeft a.toFunctor e.unitIso) ?_⟩
  intro x
  have h₁ := e.unit_vertical (a.obj x)
  have he : X.p.obj ((i.toFunctor ⋙ e.inv).obj (a.obj x)) = A.p.obj x :=
    ((inverse e).w_obj _).trans ((i.w_obj _).trans (a.w_obj _))
  rw [he] at h₁
  exact h₁

open AlgebraicGeometry AlgebraicGeometry.Stack
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


theorem object_map (p : GroupoidInAlgebraicSpaces.Hom W Y) :
    (before W).toFunctor ⋙ (pre p).toFunctor =
      (liftedAssociatedMap p.objectsMap).toFunctor ⋙ (before Y).toFunctor :=
  congrArg (fun F => (liftedFibredCategoryDown W.objects).toFunctor ⋙
    F ⋙ (quotientPrestackEquivalence Y).functor)
    (pointwiseObjectInclusion_comp_quotientPointwiseMap p)

theorem Squares.second_iso
    {f : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {q : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}
    (s : Squares f p q g) (h : DiscreteArrows Y) :
    Nonempty ((s.objectComparison h).comp (second (quotientStackMap q) (fromObject g)) ≅
      liftedAssociatedMap p.objectsMap) :=
  post_inverse (before_equiv h) (a := liftedAssociatedMap p.objectsMap)
    (b := (before W).comp (pre p)) (object_map p)

end NcCubic.Paper.RelativeFibre.Descent
