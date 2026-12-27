/- Morphisms between the images of two represented pairs in the
relative stack of pairs are exactly the Poisson isomorphisms. -/
module
public import NcCubic.PaperRelativeSiteCubics
public import NcCubic.PolarSpreadGlobal

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativePGL
open AlgebraicGeometry.Stack RelativeFibre.Descent Moving Family
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : BigFppfSite.{0}} {n : ℕ} {h : 0 < n+1} {T : Over Base}
    (s : Supports C h)
    (a : Model (quotientStack s.pair.realization)) (ht : C.Contains T.left)

abbrev pair (x : T ⟶ Total h) := term (pairFraming h) s.pair a ht x

variable [IsAffine T.left] (hN : 5 ≤ n+1)

abbrev pairCoordinates (x y : T ⟶ Total h) :
    (pair s a ht x ⟶ pair s a ht y) ≃ GlobalArrows (readPair h x).val (readPair h y).val :=
  coordinates (pairFraming h) s.pair a ht x y

def pairEquiv (x y : T ⟶ Total h) :
    (pair s a ht x ⟶ pair s a ht y) ≃ PairIso (readPair h x).val (readPair h y).val :=
  (pairCoordinates s a ht x y).trans (globalEquiv hN _ _)

theorem pairEquiv_id (x : T ⟶ Total h) :
    (pairEquiv s a ht hN x x (𝟙 _)).val = Iso.refl _ :=
  globalEquiv_one hN (readPair h x).val (pairCoordinates s a ht x x (𝟙 _))
    (coordinates_id (pairFraming h) s.pair a ht x)

variable {x y z : T ⟶ Total h}

theorem pairEquiv_comp (r : pair s a ht x ⟶ pair s a ht y)
    (t : pair s a ht y ⟶ pair s a ht z) :
    (pairEquiv s a ht hN x z (r ≫ t)).val =
      (pairEquiv s a ht hN x y r).val ≪≫ (pairEquiv s a ht hN y z t).val :=
  globalEquiv_trans hN (readPair h x).val (readPair h y).val (readPair h z).val
    (pairCoordinates s a ht x y r) (pairCoordinates s a ht y z t)
    (pairCoordinates s a ht x z (r ≫ t))
    (coordinates_comp (pairFraming h) s.pair a ht r t)

theorem pairEquiv_inv (r : pair s a ht x ≅ pair s a ht y) :
    (pairEquiv s a ht hN y x r.inv).val = (pairEquiv s a ht hN x y r.hom).val.symm :=
  globalEquiv_inv hN (readPair h x).val (readPair h y).val (pairCoordinates s a ht x y r.hom)
    (pairCoordinates s a ht y x r.inv)
    (coordinates_inv (pairFraming h) s.pair a ht r)

theorem pairEquiv_spec (r : pair s a ht x ⟶ pair s a ht y) :
    Projects (pairEquiv s a ht hN x y r).val (pairCoordinates s a ht x y r).val.val :=
  globalEquiv_spec hN _ _ _

end NcCubic.Paper.RelativeArrows.Families
