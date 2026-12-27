/- A full sub-groupoid remains full on passage to the pointwise
quotient prestack, including arrows over nonidentity base maps. -/
module
public import NcCubic.PolarRelativePoints
public import NcCubic.PolarRelativeFullExtension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


def FullSections (f : GroupoidInAlgebraicSpaces.Hom X Y) : Prop :=
  ∀ (T : (BigFppfOver C S hS)ᵒᵖ) (x y : X.objects.obj.obj T) (r : Y.arrows.obj.obj T),
    Y.source.hom.app T r = f.toGroupoidHom.mapObjects.app T x →
    Y.target.hom.app T r = f.toGroupoidHom.mapObjects.app T y →
    ∃! a : X.arrows.obj.obj T, f.toGroupoidHom.mapArrows.app T a = r ∧
      X.source.hom.app T a = x ∧ X.target.hom.app T a = y

variable {f : GroupoidInAlgebraicSpaces.Hom X Y} (h : FullSections f)

include h
theorem full_pre : (pre f).toFunctor.Full where
  map_surjective {x y} m := by
    have ht := (target_arrow m).trans
      (f.toGroupoidHom.mapObjects.naturality_apply (underlying m).op (sectionAt y)).symm
    obtain ⟨a,⟨ha,hs,ht⟩,-⟩ := h (op (site x)) (sectionAt x)
      (X.objects.obj.map (underlying m).op (sectionAt y)) (arrow m) (source_arrow m) ht
    obtain ⟨n,hb,hn⟩ := exists_morphism (x := x) (y := y) (underlying (X := Y) m) a hs ht
    exact ⟨n,morphism_ext hb (by rw [arrow_pre,hn,ha])⟩

theorem faithful_pre : (pre f).toFunctor.Faithful where
  map_injective {x y m n} e := by
    have hb : underlying m = underlying n := congrArg (underlying (X := Y)) e
    have ht := (target_arrow ((pre f).map m)).trans
      (f.toGroupoidHom.mapObjects.naturality_apply (underlying m).op (sectionAt y)).symm
    have he := h (op (site x)) (sectionAt x)
      (X.objects.obj.map (underlying m).op (sectionAt y)) (arrow ((pre f).map m))
      (source_arrow ((pre f).map m)) ht
    apply morphism_ext hb
    apply he.unique
    · exact ⟨(arrow_pre f m).symm, source_arrow m, target_arrow m⟩
    · rw [hb]
      exact ⟨(arrow_pre f n).symm.trans (congrArg arrow e.symm),source_arrow n,target_arrow n⟩

theorem fully_faithful :
    (quotientStackMap f).toFunctor.Full ∧ (quotientStackMap f).toFunctor.Faithful :=
  full_extension (presents X) (presents Y) (full_pre h) (faithful_pre h)
    (triangle f) (triangle_vertical f)

end NcCubic.Paper.RelativeFibre.Descent
