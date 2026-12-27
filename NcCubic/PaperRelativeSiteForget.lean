/- The actual leg of the relative quotient between any two models
forgets the bracket and retains the same geometric isomorphism.
The comparison at each endpoint is fixed independently of the arrow. -/
module
public import NcCubic.PaperRelativeSitePointMap
public import NcCubic.PaperRelativeSitePairs

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativePGL
open AlgebraicGeometry.Stack RelativeFibre.Descent Moving Family
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : BigFppfSite.{0}} {n : ℕ} {h : 0 < n+1} {T : Over Base}
    (s : Supports C h)
    (a : Model (quotientStack s.pair.realization))
    (c : Model (quotientStack s.cubic.realization)) (ht : C.Contains T.left)

local notation "U" => Space.schemeSiteObject C s.pair.base (X := T) ht

theorem forgetObj (x : T ⟶ Total h) :
    (RelativeFibre.Descent.evaluation
      (RelativeFibre.realize s.pair s.cubic (forgetProjective h).hom) U).obj
        (atSite (pairFraming h) s.pair ht x) =
      atSite (baseFraming h) s.cubic ht (x ≫ RelativeScheme.projection h) := by
  apply (Space.siteToOver C s.pair.base).map_injective
  change (x ≫ pairMap h) ≫ forgetPairs (n+1) = (x ≫ RelativeScheme.projection h) ≫ baseMap h
  rw [Category.assoc, RelativePGL.forget_eq, Category.assoc]

abbrev forgetOnFibre :=
  CategoryTheory.Functor.fiberFunctorOfCompEq (a.leg c s.forget).w U

def forgetIso (x : T ⟶ Total h) :
    cubic s c ht (x ≫ RelativeScheme.projection h) ≅
      (forgetOnFibre s a c ht).obj (pair s a ht x) :=
  onObject (RelativeFibre.realize s.pair s.cubic (forgetProjective h).hom) U a c (forgetObj s ht x)

variable {x y : T ⟶ Total h}

def forgetArrow (r : pair s a ht x ⟶ pair s a ht y) :
    cubic s c ht (x ≫ RelativeScheme.projection h) ⟶
      cubic s c ht (y ≫ RelativeScheme.projection h) :=
  (forgetIso s a c ht x).hom ≫ (forgetOnFibre s a c ht).map r ≫ (forgetIso s a c ht y).inv

variable [IsAffine T.left]

theorem forgetCoordinates (r : pair s a ht x ⟶ pair s a ht y) :
    (cubicCoordinates s c ht _ _ (forgetArrow s a c ht r)).val =
      (pairCoordinates s a ht x y r).val := by
  have h₁ := group_onArrow s.pair s.cubic (forgetProjective h) a c
    (forgetObj s ht x) (forgetObj s ht y) r
  change _ = _ ≫ 𝟙 _ at h₁
  rw [Category.comp_id] at h₁
  exact congrArg (RelativePGL.value (n+1) T) h₁

theorem forget_isomorphism (hN : 5 ≤ n+1) (r : pair s a ht x ⟶ pair s a ht y) :
    cubicEquiv s c ht hN _ _ (forgetArrow s a c ht r) =
      (pairEquiv s a ht hN x y r).val :=
  globalEquiv_forget hN (readPair h x).val (readPair h y).val (pairCoordinates s a ht x y r)
    (cubicCoordinates s c ht _ _ (forgetArrow s a c ht r)) (forgetCoordinates s a c ht r)

end NcCubic.Paper.RelativeArrows.Families
