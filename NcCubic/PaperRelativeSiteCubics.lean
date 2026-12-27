/- Morphisms between the images of two smooth cubic equations in
the relative stack of cubics are the actual scheme isomorphisms. -/
module
public import NcCubic.PaperRelativeSiteFrames
public import NcCubic.PolarSpreadCubic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativePGL
open AlgebraicGeometry.Stack RelativeFibre.Descent Moving Family
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : BigFppfSite.{0}} {n : ℕ} {h : 0 < n+1} {T : Over Base}
    (s : Supports C h)
    (c : Model (quotientStack s.cubic.realization)) (ht : C.Contains T.left)

abbrev cubic (x : T ⟶ BaseSpace h) := term (baseFraming h) s.cubic c ht x

variable [IsAffine T.left] (hN : 5 ≤ n+1)

abbrev cubicCoordinates (x y : T ⟶ BaseSpace h) :
    (cubic s c ht x ⟶ cubic s c ht y) ≃ CubicArrows (readBase h x) (readBase h y) :=
  coordinates (baseFraming h) s.cubic c ht x y

def cubicEquiv (x y : T ⟶ BaseSpace h) :
    (cubic s c ht x ⟶ cubic s c ht y) ≃ (over (readBase h x) ≅ over (readBase h y)) :=
  (cubicCoordinates s c ht x y).trans (globalCubicEquiv hN _ _)

theorem cubicEquiv_id (x : T ⟶ BaseSpace h) :
    cubicEquiv s c ht hN x x (𝟙 _) = Iso.refl _ :=
  globalCubicEquiv_one hN (readBase h x) (cubicCoordinates s c ht x x (𝟙 _))
    (coordinates_id (baseFraming h) s.cubic c ht x)

variable {x y z : T ⟶ BaseSpace h}

theorem cubicEquiv_comp (r : cubic s c ht x ⟶ cubic s c ht y)
    (t : cubic s c ht y ⟶ cubic s c ht z) :
    cubicEquiv s c ht hN x z (r ≫ t) =
      cubicEquiv s c ht hN x y r ≪≫ cubicEquiv s c ht hN y z t :=
  globalCubicEquiv_trans hN (readBase h x) (readBase h y) (readBase h z)
    (cubicCoordinates s c ht x y r) (cubicCoordinates s c ht y z t)
    (cubicCoordinates s c ht x z (r ≫ t))
    (coordinates_comp (baseFraming h) s.cubic c ht r t)

theorem cubicEquiv_inv (r : cubic s c ht x ≅ cubic s c ht y) :
    cubicEquiv s c ht hN y x r.inv = (cubicEquiv s c ht hN x y r.hom).symm :=
  globalCubicEquiv_inv hN (readBase h x) (readBase h y) (cubicCoordinates s c ht x y r.hom)
    (cubicCoordinates s c ht y x r.inv)
    (coordinates_inv (baseFraming h) s.cubic c ht r)

theorem cubicEquiv_spec (r : cubic s c ht x ⟶ cubic s c ht y) :
    Projects (cubicEquiv s c ht hN x y r) (cubicCoordinates s c ht x y r).val.val :=
  globalCubicEquiv_spec hN _ _ _

end NcCubic.Paper.RelativeArrows.Families
