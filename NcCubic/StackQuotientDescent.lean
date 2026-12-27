/- The canonical projection on classes of field-valued points is
surjective and invariant under every arrow of the groupoid. -/
module
public import NcCubic.StackQuotientField
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.FieldChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor AlgebraicGeometry.Stack
open Opposite
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
  {A : AlgebraicSpaces C S hS} (G : GroupoidInAlgebraicSpaces C S hS A)

abbrev atlasPoints := Space.points C S hS G.objects.obj
abbrev arrowPoints := Space.points C S hS G.arrows.obj

def read (p : Test G) : Point G :=
  pointClass C S hS _ _ (present G p)

theorem read_eq {p q : Test G} (f : (present G p).obj ⟶ (present G q).obj) :
    read G p = read G q :=
  (class_eq_class_iff_hasCommonExtension C S hS _ _ _ _).mpr
    ⟨present G p, ⟨𝟙 _⟩, ⟨f⟩⟩

theorem read_dominates {p q : Test G}
    (h : Space.FieldValuedPoint.Dominates C S hS G.objects.obj p q) :
    read G p = read G q := by
  obtain ⟨f,hf⟩ := h
  let a : view G p ⟶ view G q := ⟨f, eqToHom hf.symm⟩
  exact read_eq G ((pointwiseToQuotientStack G).map a)

def descend : atlasPoints G → Point G := Quot.lift (read G) fun _ _ h => by
  obtain ⟨r,ha,hb⟩ := h
  exact (read_dominates G ha).symm.trans (read_dominates G hb)

theorem descend_test (p : Test G) :
    descend G (p.class C S hS G.objects.obj) = read G p := rfl

theorem onto : Function.Surjective (descend G) := by
  intro z
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  obtain ⟨r,⟨a⟩⟩ := cover G p
  exact ⟨r.class C S hS _,(class_eq_class_iff_hasCommonExtension C S hS _ _ _ _).mpr
    ⟨present G r,⟨𝟙 _⟩,⟨a⟩⟩⟩

abbrev source : arrowPoints G → atlasPoints G :=
  Space.pointsMap C S hS G.arrows.obj G.source.hom
abbrev target : arrowPoints G → atlasPoints G :=
  Space.pointsMap C S hS G.arrows.obj G.target.hom

theorem invariant (z : arrowPoints G) :
    descend G (source G z) = descend G (target G z) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep z
  exact read_eq G (p := Space.FieldValuedPoint.map C S hS _ G.source.hom r)
    (q := Space.FieldValuedPoint.map C S hS _ G.target.hom r)
    ((quotientStackTwoArrow G).app ⟨r.siteObject,Discrete.mk r.value⟩)

end NcCubic.Paper.StackQuotient.FieldChart
