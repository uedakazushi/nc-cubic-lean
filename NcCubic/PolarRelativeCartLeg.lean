/- Change of the models of a morphism of fibred categories
respects the comparison arrows over a restriction. -/
module
public import NcCubic.PolarRelativeIsoLeg
public import NcCubic.PolarRelativeIsoTransport

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent.Model
open CategoryTheory CategoryTheory.Functor
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

theorem across {A B E D : Type 1} [Category.{0} A] [Category.{0} B]
    [Category.{1} E] [Category.{1} D] (L : E ⥤ A) (R : A ⥤ E) (F : E ⥤ D) (M : D ⥤ B)
    {X X' : E} {Y Y' : D} {U : A} {V : B}
    (a : X' ⟶ X) (b : Y' ⟶ Y) (s : U ⟶ L.obj X) (t : V ⟶ M.obj Y)
    (i : L.obj X' ⟶ U) (j : V ⟶ M.obj Y')
    (p : Y ⟶ F.obj X) (q : Y' ⟶ F.obj X')
    (e : X ⟶ R.obj (L.obj X)) (d : X' ⟶ R.obj (L.obj X'))
    (hi : i ≫ s = L.map a) (hj : j ≫ M.map b = t) (hq : q ≫ F.map a = b ≫ p)
    (hd : d ≫ R.map (L.map a) = a ≫ e) :
    (j ≫ M.map (q ≫ F.map d) ≫ M.map (F.map (R.map i))) ≫ M.map (F.map (R.map s)) =
      t ≫ M.map (p ≫ F.map e) := by
  rw [Category.assoc,Category.assoc,← M.map_comp (F.map _) (F.map _),
    ← F.map_comp (R.map _) (R.map _),← R.map_comp,hi,← M.map_comp (q ≫ _) (F.map _),
    Category.assoc,← F.map_comp,hd,F.map_comp,← Category.assoc q,hq,Category.assoc b,
    M.map_comp b,← Category.assoc,hj]

end NcCubic.Paper.RelativeFibre.Descent.Model
