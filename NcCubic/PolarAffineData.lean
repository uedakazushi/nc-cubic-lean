/- Denominator data on principal subopens of the standard affine cover.
Both the source and the target equation may vary over the coefficient ring. -/
module
public import NcCubic.PolarMovingBase

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

abbrev loc {R : Type} [CommRing R] (b : R) := algebraMap R (Localization.Away b)

abbrev patch (F : Equation (n+1) A) (i : Fin (n+1)) (b : F.Chart i) :
    Spec (CommRingCat.of (Localization.Away b)) ⟶ F.hypersurface :=
  Spec.map (ofHom (loc b)) ≫ chartι F i

variable [IsLocalRing A] {F G : Equation (n+1) A}

structure Patches (φ : over F ≅ over G) where
  b : ∀ i, F.Chart i
  small : ∀ i, b i - 1 ∈ (IsLocalRing.maximalIdeal A).map ((F.chart i).comp C)
  toRing : ∀ i, G.Chart i →+* Localization.Away (b i)
  commutes : ∀ i, Spec.map (ofHom (toRing i)) ≫ chartι G i =
    Spec.map (ofHom (loc (b i))) ≫ chartι F i ≫ φ.hom.left
  r : ℕ
  w : ∀ i, Fin (n+1) → F.Chart i
  ratio : ∀ i a, loc (b i) (w i a) =
    loc (b i) (b i) ^ r * toRing i (G.chart i (X a))

namespace Patches

variable {φ : over F ≅ over G} (T : Patches φ)

abbrev source (i : Fin (n+1)) := patch F i (T.b i)

theorem constant (i : Fin (n+1)) (a : A) :
    T.toRing i (G.chart i (C a)) = loc (T.b i) (F.chart i (C a)) := by
  have h := congrArg (· ≫ projection G) (T.commutes i)
  have hw : φ.hom.left ≫ projection G = projection F := Over.w φ.hom
  rw [Category.assoc _ (chartι G i),chartι_projection,
    Category.assoc _ (chartι F i ≫ φ.hom.left),Category.assoc (chartι F i),hw,
    chartι_projection,← Spec.map_comp,← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg (fun x => x.hom) (Spec.map_injective h)) a

end Patches

end NcCubic.Paper.Moving
