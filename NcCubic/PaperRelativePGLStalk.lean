/- Morphisms of schemes can be tested on affine local test schemes.
This also detects equality of maps on nilpotents. -/
module
public import NcCubic.PaperRelativeSchemeSections
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
variable {X Y : Scheme.{0}}

theorem stalk_ext {R : CommRingCat.{0}} {p q : Y} (e : p = q)
    (u : Y.presheaf.stalk p ⟶ R) (v : Y.presheaf.stalk q ⟶ R)
    (h : Spec.map u ≫ Y.fromSpecStalk p = Spec.map v ≫ Y.fromSpecStalk q) :
    u = (Y.presheaf.stalkCongr (e ▸ Inseparable.rfl)).hom ≫ v := by
  subst q
  have he := Spec.map_injective ((cancel_mono (Y.fromSpecStalk p)).mp h)
  simpa using he

theorem test_stalk {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have he (x : X) : f x = g x := by
    have hu := congrArg (fun k : Spec (X.presheaf.stalk x) ⟶ Y =>
      k (IsLocalRing.closedPoint (X.presheaf.stalk x))) (h x)
    change f (X.fromSpecStalk x (IsLocalRing.closedPoint _)) =
      g (X.fromSpecStalk x (IsLocalRing.closedPoint _)) at hu
    rwa [Scheme.fromSpecStalk_closedPoint] at hu
  have hb : f.base = g.base := by ext x; exact he x
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  have ht : f.toLRSHom.toShHom = g.toLRSHom.toShHom := by
    apply SheafedSpace.hom_stalk_ext _ _ hb
    intro x
    apply stalk_ext (he x) (f.stalkMap x) (g.stalkMap x)
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk,h]
  exact congrArg (fun z => z.hom) ht

abbrev localTest (S : Over Base) (x : S.left) : Over Base :=
  Over.mk (S.left.fromSpecStalk x ≫ S.hom)

def atStalk (S : Over Base) (x : S.left) : localTest S x ⟶ S :=
  Over.homMk (S.left.fromSpecStalk x) rfl

theorem test_local {S : Over Base} {f g : S.left ⟶ Y}
    (h : ∀ (T : Over Base) [IsAffine T.left] [IsLocalRing (Global T)] (i : T ⟶ S),
      i.left ≫ f = i.left ≫ g) : f = g := by
  apply test_stalk
  intro x
  have : IsAffine (localTest S x).left :=
    inferInstanceAs (IsAffine (Spec (S.left.presheaf.stalk x)))
  have : IsLocalRing (Global (localTest S x)) :=
    (Scheme.ΓSpecIso (S.left.presheaf.stalk x)).symm.commRingCatIsoToRingEquiv.isLocalRing
  exact h _ (atStalk S x)

end NcCubic.Paper.RelativePGL
