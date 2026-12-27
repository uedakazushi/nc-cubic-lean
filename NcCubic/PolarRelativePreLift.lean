/- A cartesian source square lifts each vertical arrow on the
pointwise quotient prestack over its specified source. -/
module
public import NcCubic.PolarRelativeCasting

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack CategoryTheory.Functor
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}

theorem lifts_pre (q : GroupoidInAlgebraicSpaces.Hom X Z)
    (hq : IsPullback q.toGroupoidHom.mapArrows X.source.hom Z.source.hom
      q.toGroupoidHom.mapObjects) : Lifts (pre q) := by
  rintro T ⟨U,x⟩ ⟨V,z⟩ a ha
  have hu : U = T := IsHomLift.domain_eq (quotientPrestack Z).p (𝟙 T) a
  have hv : V = T := IsHomLift.codomain_eq (quotientPrestack Z).p (𝟙 T) a
  subst U V
  change (pre q).obj (mk X T x) ⟶ mk Z T z at a
  have hb : underlying a = 𝟙 T := by
    have e := IsHomLift.fac' (quotientPrestack Z).p (𝟙 T) a
    change underlying a = eqToHom (rfl : T = T) ≫ 𝟙 T ≫ eqToHom (rfl : T = T) at e
    simpa using e
  have ht : Z.target.hom.app (op T) (arrow a) = z := by
    change Z.target.hom.app (op (site ((pre q).obj (mk X T x)))) _ = _
    rw [target_arrow,hb]
    exact Z.objects.obj.map_id_apply (op T) z
  obtain ⟨r,hr,hs⟩ := Types.exists_of_isPullback (app_pullback hq (op T)) (arrow a) x
    (source_arrow a)
  let y := X.target.hom.app (op T) r
  have he : q.toGroupoidHom.mapObjects.app (op T) y = z :=
    (q.toGroupoidHom.map_target (op T) r).symm.trans
      ((congrArg (Z.target.hom.app (op T)) hr).trans ht)
  obtain ⟨u,hu,hru⟩ := exists_morphism (x := mk X T x) (y := mk X T y) (𝟙 T) r hs
    (X.objects.obj.map_id_apply (op T) y).symm
  refine ⟨mk X T y,congrArg (mk Z T) he,u,?_,?_⟩
  · exact IsHomLift.of_fac' _ _ _ rfl rfl (by
      change underlying u = eqToHom (rfl : T = T) ≫ 𝟙 T ≫ eqToHom (rfl : T = T)
      simpa using hu)
  · apply (cast (x := (pre q).obj (mk X T x)) _ a he).mpr
    exact ⟨hu.trans hb.symm,(arrow_pre _ _).trans
      ((congrArg (q.toGroupoidHom.mapArrows.app (op T)) hru).trans hr)⟩

end NcCubic.Paper.RelativeFibre.Descent
