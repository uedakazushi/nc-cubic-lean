/- On a represented base the two comparison maps through the
atlases are the original scheme maps, with no universe lifts. -/
module
public import NcCubic.PolarRelativeTransfer
public import NcCubic.PolarRelativeModels
public import NcCubic.PolarRelativeStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

open Model (cfg mor)
variable (a : Model (quotientStack X)) (c : Model (quotientStack Z))

def atlas (G : GroupoidInAlgebraicSpaces C S hS B) (m : Model (quotientStack G)) :
    fibredCategory C S hS G.objects.obj ⟶ m.cfg :=
  Bicategory.InducedBicategory.mkHom
    ((quotientStackProjection G).comp m.equivBased.inverse)

abbrev onObjects {A D : GroupoidInAlgebraicSpaces C S hS B}
    (f : GroupoidInAlgebraicSpaces.Hom A D) :
    fibredCategory C S hS A.objects.obj ⟶ fibredCategory C S hS D.objects.obj :=
  (associatedMap C S hS f.toGroupoidHom.mapObjects).1

theorem atlas_leg (f : GroupoidInAlgebraicSpaces.Hom W X) :
    (schemeModel W).mor a (fromObject f) = onObjects f ≫ atlas X a := by
  have he : fromObject f = (liftedFibredCategoryDown W.objects).comp
      ((objectSpaceMap f).comp (quotientStackProjection X)) := based_eq (fromObject_eq f)
  rw [he]
  rfl

theorem object_square (i : GroupoidInAlgebraicSpaces.Hom W X)
    (p : GroupoidInAlgebraicSpaces.Hom W Y)
    (f : GroupoidInAlgebraicSpaces.Hom X Z)
    (g : GroupoidInAlgebraicSpaces.Hom Y Z)
    (u : represented W ⥤ᵇ product (quotientStackMap f) (fromObject g))
    (hu : CategoryTheory.Functor.IsEquivalenceOver (represented W).p
      (product (quotientStackMap f) (fromObject g)).p u.toFunctor)
    (e : (u.comp (first _ _)).toFunctor = (fromObject i).toFunctor)
    (e' : u.comp (second _ _) ≅ liftedAssociatedMap p.objectsMap) :
    Square (onObjects i ≫ atlas X a) (onObjects p)
      (a.mor c (quotientStackMap f)) (onObjects g ≫ atlas Z c) := by
  have h := Model.square a (schemeModel Y) c (schemeModel W)
    (fromObject i) (liftedAssociatedMap p.objectsMap) (quotientStackMap f) (fromObject g)
    u hu (eqToIso (based_eq e)) e'
  rw [atlas_leg,atlas_leg] at h
  exact h

theorem gerbe_square (b : Model (quotientStack Y)) (d : Model (quotientStack W))
    {i : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {f : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}
    (s : StackSquare i p f g) :
    Square (d.mor a (quotientStackMap i)) (d.mor b (quotientStackMap p))
      (a.mor c (quotientStackMap f)) (b.mor c (quotientStackMap g)) := by
  obtain ⟨u,⟨hu⟩,⟨e⟩,⟨e'⟩⟩ := s
  exact Model.square a b c d _ _ _ _ u hu e e'

end NcCubic.Paper.RelativeFibre.Descent
