/- Cartesian squares of presentations induce strict squares on the
pointwise quotient prestacks, before stackification. -/
module
public import NcCubic.PolarRelativeCasting

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

structure Squares (f : GroupoidInAlgebraicSpaces.Hom W X)
    (p : GroupoidInAlgebraicSpaces.Hom W Y) (q : GroupoidInAlgebraicSpaces.Hom X Z)
    (g : GroupoidInAlgebraicSpaces.Hom Y Z) : Prop where
  objects : IsPullback f.toGroupoidHom.mapObjects p.toGroupoidHom.mapObjects
    q.toGroupoidHom.mapObjects g.toGroupoidHom.mapObjects
  arrows : IsPullback f.toGroupoidHom.mapArrows p.toGroupoidHom.mapArrows
    q.toGroupoidHom.mapArrows g.toGroupoidHom.mapArrows

namespace Squares
variable {f : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {q : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}
    (s : Squares f p q g)

include s in
theorem comm (x : Pt W) :
    sectionAt ((pre q).obj ((pre f).obj x)) = sectionAt ((pre g).obj ((pre p).obj x)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app s.objects.w (op (site x))) (sectionAt x)

theorem natural {w w' : Pt W} (m : w ⟶ w') :
    (pre q).map ((pre f).map m) ≫ eqToHom (congrArg (Descent.mk Z (site w')) (s.comm w')) =
      eqToHom (congrArg (Descent.mk Z (site w)) (s.comm w)) ≫ (pre g).map ((pre p).map m) := by
  apply (transport _ _ (s.comm w) (s.comm w')).mpr
  refine ⟨rfl,?_⟩
  rw [arrow_pre,arrow_pre,arrow_pre,arrow_pre]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s.arrows.w (op (site w))) (arrow m)

include s in
theorem lift_objects (x : Pt X) (y : Pt Y) (e : (pre q).obj x = (pre g).obj y) :
    ∃ w : Pt W, (pre f).obj w = x ∧ (pre p).obj w = y := by
  obtain ⟨T,x⟩ := x
  obtain ⟨U,y⟩ := y
  have he : T = U := congrArg (site (X := Z)) e
  subst U
  have hh := mk_inj (T := T) (X := Z) (q.toGroupoidHom.mapObjects.app (op T) x)
    (g.toGroupoidHom.mapObjects.app (op T) y) e
  obtain ⟨w,hx,hy⟩ := Types.exists_of_isPullback (app_pullback s.objects (op T)) x y hh
  exact ⟨Descent.mk W T w,congrArg (Descent.mk X T) hx,congrArg (Descent.mk Y T) hy⟩

include s in
theorem arrow_source (x : Pt W) (r : W.arrows.obj.obj (op (site x)))
    (hf : X.source.hom.app (op (site x)) (f.toGroupoidHom.mapArrows.app _ r) =
      sectionAt ((pre f).obj x))
    (hp : Y.source.hom.app (op (site x)) (p.toGroupoidHom.mapArrows.app _ r) =
      sectionAt ((pre p).obj x)) :
    W.source.hom.app (op (site x)) r = sectionAt x :=
  Types.ext_of_isPullback (app_pullback s.objects (op (site x)))
    ((f.toGroupoidHom.map_source _ r).symm.trans hf)
    ((p.toGroupoidHom.map_source _ r).symm.trans hp)

include s in
theorem arrow_target {x y : Pt W} (u : site x ⟶ site y)
    (r : W.arrows.obj.obj (op (site x)))
    (hf : X.target.hom.app (op (site x)) (f.toGroupoidHom.mapArrows.app _ r) =
      X.objects.obj.map u.op (sectionAt ((pre f).obj y)))
    (hp : Y.target.hom.app (op (site x)) (p.toGroupoidHom.mapArrows.app _ r) =
      Y.objects.obj.map u.op (sectionAt ((pre p).obj y))) :
    W.target.hom.app (op (site x)) r = W.objects.obj.map u.op (sectionAt y) :=
  Types.ext_of_isPullback (app_pullback s.objects (op (site x)))
    ((f.toGroupoidHom.map_target _ r).symm.trans
      (hf.trans (f.toGroupoidHom.mapObjects.naturality_apply u.op _).symm))
    ((p.toGroupoidHom.map_target _ r).symm.trans
      (hp.trans (p.toGroupoidHom.mapObjects.naturality_apply u.op _).symm))

end Squares
end NcCubic.Paper.RelativeFibre.Descent
