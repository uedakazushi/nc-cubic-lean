/- Pullback of twisted-form coefficients uses the exterior-power
map induced by the cotangent map, including exterior degree zero. -/
module
public import NcCubic.PaperLogSectionsPullSection
public import NcCubic.Geometry.ImmersionExterior
public import NcCubic.Geometry.ImmersionCotangent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackProd
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerProdSheaf

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open CategoryTheory AlgebraicGeometry Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Pullback
variable {X Y : Scheme.{0}} (i : X ⟶ Y) {A B : Y.Modules} {C D : X.Modules}
    (φ : (Scheme.Modules.pullback i).obj A ⟶ C) {U V : Y.Opens}

open Geometry.ImmersionBivector

def product (A : Y.Modules) (p : ℕ) (s : Fin p → Γ(A,U)) :
    Γ(Scheme.Modules.exteriorPower A (p : ℤ),U) :=
  (Scheme.Modules.exteriorAlgebra A).toPresheafGradedAlgebra.homogeneousProd (op U) p
    (fun j => (Scheme.Modules.exteriorGenerator A).val.app (op U) (s j))

theorem product_map {M : Y.Modules} (τ : A ⟶ M) (p : ℕ) (s : Fin p → Γ(A,U)) :
    (Scheme.Modules.exteriorPowerMap τ (p : ℤ)).val.app (op U) (product A p s) =
      product M p (fun j => τ.val.app (op U) (s j)) := by
  let hA := Scheme.Modules.isExteriorAlgebra_exteriorAlgebra A
  let hM := Scheme.Modules.isExteriorAlgebra_exteriorAlgebra M
  exact (hA.map hM τ).app_homogeneousProd_comp τ (hA.map_app_one hM τ) (op U) p s

theorem product_pull (p : ℕ) (s : Fin p → Γ(A,U)) :
    sectionMap i (exteriorPullbackIso i A (p : ℤ)).hom U (product A p s) =
      product ((Scheme.Modules.pullback i).obj A) p (fun j =>
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A).val.app (op U) (s j)) :=
  Stacks.PullbackExteriorAlgebra.pieceIso_homogeneousProd i.toLRSHom.toShHom
    (Scheme.Modules.exteriorAlgebra A) (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra A)
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra ((Scheme.Modules.pullback i).obj A))
    (op U) p s

variable (f : Y ⟶ Spec (CommRingCat.of ℂ)) {p : ℕ}

def formsMap (p : ℕ) : (Scheme.Modules.pullback i).obj (differentialForms f p) ⟶
    differentialForms (i ≫ f) p :=
  (exteriorPullbackIso i (Scheme.Hom.relativeDifferentials f) (p : ℤ)).hom ≫
    Scheme.Modules.exteriorPowerMap (cotangentMap i f) (p : ℤ)

theorem basic (q : Fin p → Γ(Y,U)) :
    sectionMap i (formsMap i f p) U (basicForm f p q) =
      basicForm (i ≫ f) p (fun j => (i.app U).hom (q j)) := by
  let s := fun j => (Scheme.Hom.universalRelativeDerivation f).d (X := op U) (q j)
  refine (congrArg ((Scheme.Modules.exteriorPowerMap (cotangentMap i f) (p : ℤ)).val.app
    (op (i ⁻¹ᵁ U))) (product_pull i p s)).trans ?_
  refine (product_map (cotangentMap i f) p _).trans ?_
  exact congrArg (product (Scheme.Hom.relativeDifferentials (i ≫ f)) p (U := i ⁻¹ᵁ U))
    (funext fun j => cotangentMap_on_differentials i f U (q j))

theorem localForm_map (d : Fin (p+1) → ℕ) (q : Fin (p+1) → Γ(Y,U)) :
    sectionMap i (formsMap i f p) U (localForm f d q) =
      localForm (i ≫ f) d (fun j => (i.app U).hom (q j)) := by
  rw [localForm,localForm,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul,sectionMap_smul,map_mul,map_natCast,basic]

end Pullback

end NcCubic.Paper.Log.Sections
