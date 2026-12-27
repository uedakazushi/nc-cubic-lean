/- The strict and weak pullbacks agree before descent. Hence
stackification gives the canonical weak pullback after descent. -/
module
public import NcCubic.PolarRelativePreSquare
public import NcCubic.PolarRelativePreLift
public import NcCubic.PolarRelativeUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


namespace Squares
variable {f : GroupoidInAlgebraicSpaces.Hom W X} {p : GroupoidInAlgebraicSpaces.Hom W Y}
    {q : GroupoidInAlgebraicSpaces.Hom X Z} {g : GroupoidInAlgebraicSpaces.Hom Y Z}
    (s : Squares f p q g)


theorem lift_arrows {w w' : Pt W} (a : (pre f).obj w ⟶ (pre f).obj w')
    (b : (pre p).obj w ⟶ (pre p).obj w')
    (e : (pre q).map a ≫ eqToHom (congrArg (Descent.mk Z (site w')) (s.comm w')) =
      eqToHom (congrArg (Descent.mk Z (site w)) (s.comm w)) ≫ (pre g).map b) :
    ∃! m : w ⟶ w', (pre f).map m = a ∧ (pre p).map m = b := by
  obtain ⟨hb,ha⟩ := (transport ((pre q).map a) ((pre g).map b) (s.comm w) (s.comm w')).mp e
  change underlying a = underlying b at hb
  rw [arrow_pre,arrow_pre] at ha
  obtain ⟨r,hf,hp⟩ := Types.exists_of_isPullback (app_pullback s.arrows (op (site w)))
    (arrow a) (arrow b) ha
  have hs := s.arrow_source w r (by rw [hf]; exact source_arrow a)
    (by rw [hp]; exact source_arrow b)
  have ht := s.arrow_target (x := w) (y := w') (underlying (X := X) a) r
    (by rw [hf]; exact target_arrow a) (by rw [hp,hb]; exact target_arrow b)
  obtain ⟨m,hu,hr⟩ := exists_morphism (x := w) (y := w') (underlying (X := X) a) r hs ht
  have ma : (pre f).map m = a := morphism_ext hu (by rw [arrow_pre,hr,hf])
  have mb : (pre p).map m = b := morphism_ext (hu.trans hb) (by rw [arrow_pre,hr,hp])
  refine ⟨m,⟨ma,mb⟩,?_⟩
  rintro n ⟨hna,hnb⟩
  apply morphism_ext (m := n) (n := m) (show underlying ((pre f).map n) = underlying ((pre f).map m)
    from congrArg underlying (hna.trans ma.symm))
  apply Types.ext_of_isPullback (app_pullback s.arrows (op (site w)))
  · exact (arrow_pre f n).symm.trans ((congrArg arrow (hna.trans ma.symm)).trans (arrow_pre f m))
  · exact (arrow_pre p n).symm.trans ((congrArg arrow (hnb.trans mb.symm)).trans (arrow_pre p m))

include s in
theorem strict : Strict (pre f) (pre p) (pre q) (pre g) where
  comm w := congrArg (Descent.mk Z (site w)) (s.comm w)
  natural := s.natural
  objects := s.lift_objects
  arrows := s.lift_arrows

theorem identifies (hq : IsPullback q.toGroupoidHom.mapArrows X.source.hom Z.source.hom
    q.toGroupoidHom.mapObjects) :
    Identifies (eta W) (s.strict.compare.comp (toProduct q g)) :=
  presents_unique (presents W) (presents_precomp (presents_toProduct q g) _ (presents W).source
    (s.strict.equiv (presents X).source (presents Y).source (lifts_pre q hq)))

end Squares
end NcCubic.Paper.RelativeFibre.Descent
