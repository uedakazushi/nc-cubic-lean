/- Restricting a scheme action along a stable subobject. -/
module
public import NcCubic.PaperRelativeSchemePointAction

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme.PointAction
open AlgebraicGeometry CategoryTheory SchemeOrbit CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

variable {G U V : Over Base} [GrpObj G] (a : PointAction G V) (inc : U ⟶ V)

def Stable : Prop :=
  ∀ ⦃T : Over Base⦄ (g : T ⟶ G) (x : T ⟶ U), ∃ y : T ⟶ U, y ≫ inc = a.act g (x ≫ inc)

variable (h : a.Stable inc)
def restrictAct {T : Over Base} (g : T ⟶ G) (x : T ⟶ U) : T ⟶ U :=
  (h g x).choose

theorem restrictAct_comp {T : Over Base} (g : T ⟶ G) (x : T ⟶ U) :
    a.restrictAct inc h g x ≫ inc = a.act g (x ≫ inc) := (h g x).choose_spec

def restrict [Mono inc] : PointAction G U where
  act := a.restrictAct inc h
  natural f g x := by
    rw [← cancel_mono inc,Category.assoc,restrictAct_comp,restrictAct_comp,
      a.natural,Category.assoc]
  one x := by rw [← cancel_mono inc,restrictAct_comp,a.one]
  mul g k x := by rw [← cancel_mono inc,restrictAct_comp,restrictAct_comp,restrictAct_comp,a.mul]

theorem restrict_comp [Mono inc] {T : Over Base} (g : T ⟶ G) (x : T ⟶ U) :
    (a.restrict inc h).act g x ≫ inc = a.act g (x ≫ inc) := a.restrictAct_comp inc h g x

end NcCubic.Paper.RelativeScheme.PointAction
