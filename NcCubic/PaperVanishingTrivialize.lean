/- Tensoring sections by a local generator is bijective on its entire
open domain, without an affineness condition on that domain. -/
module

public import NcCubic.PaperVanishingFrameIso
public import NcCubic.PaperVanishingTensorSection
public import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.GeneralModule

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.SheafOfModules.TensorGenerator (tensorSectionsEquiv tensorSectionsEquiv_apply)
attribute [local implicit_reducible] Stacks.SheafOfModules.TensorSheafification.structureSheaf
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} (A B : X.Modules) (W : X.Opens)

set_option maxHeartbeats 800000 in
theorem tmul_bijective (e : B.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (t : Γ(B,W)) (ht : ((e.inv.val.app (op (Over.mk (𝟙 W)))).hom (1 : Γ(X,W))) = t) :
    Function.Bijective (fun s : Γ(A,W) => tmul A B s t) := by
  subst t
  let E : Γ(A,W) ≃ₗ[Γ(X,W)] Γ(tensor A B,W) :=
    tensorSectionsEquiv X.sheaf.obj X.ringCatSheaf.property W A B e
  have he : ⇑E = (fun s : Γ(A,W) =>
      tmul A B s ((e.inv.val.app (op (Over.mk (𝟙 W)))).hom (1 : Γ(X,W)))) := by
    funext s
    exact tensorSectionsEquiv_apply X.sheaf.obj X.ringCatSheaf.property W A B e s
  rw [← he]
  exact E.bijective

namespace Variety
theorem frame_bijection {r n : ℕ} (Z : Variety r n) (t : ℤ) (M : Z.scheme.Modules)
    (a : Idx r) (W : Z.scheme.Opens) (ha : W ≤ Z.U a) :
    Function.Bijective (fun u : Γ(M,W) => tmul M (Z.line t) u (Z.frame t a ha)) :=
  tmul_bijective M (Z.line t) W (Z.frameIso t a ha) _ (Z.frameIso_one t a ha)

end Variety
end NcCubic.Paper.LowTwist
