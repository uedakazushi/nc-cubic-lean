/- Pulling local sections through a morphism of modules on the
inverse image. The formula includes the adjunction unit. -/
module
public import NcCubic.PaperLogSectionsLocal

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open CategoryTheory AlgebraicGeometry Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Pullback
variable {X Y : Scheme.{0}} (i : X ⟶ Y) {A B : Y.Modules} {C D : X.Modules}
    (φ : (Scheme.Modules.pullback i).obj A ⟶ C) {U V : Y.Opens}

def sectionMap (U : Y.Opens) : Γ(A,U) →+ Γ(C,i ⁻¹ᵁ U) :=
  (φ.val.app (op (i ⁻¹ᵁ U))).hom.toAddMonoidHom.comp
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A).val.app (op U)).hom.toAddMonoidHom

theorem sectionMap_apply (s : Γ(A,U)) :
    sectionMap i φ U s =
      φ.val.app (op (i ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A).val.app (op U) s) := rfl

theorem sectionMap_smul (c : Γ(Y,U)) (s : Γ(A,U)) :
    sectionMap i φ U (c • s) = (i.app U).hom c • sectionMap i φ U s := by
  let ψ := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv A C φ
  exact (ψ.val.app (op U)).hom.map_smul c s

theorem sectionMap_res (h : V ≤ U) (s : Γ(A,U)) :
    restrict C (i.preimage_mono h) (sectionMap i φ U s) =
      sectionMap i φ V (restrict A h s) := by
  let ψ := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv A C φ
  exact (PresheafOfModules.naturality_apply ψ.val (homOfLE h).op s).symm

end Pullback

end NcCubic.Paper.Log.Sections
