/- Tensor pullback on simple tensors of sections, via the canonical
comparison of Stacks 01CD. -/
module
public import NcCubic.PaperLogSectionsPullSection
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open CategoryTheory AlgebraicGeometry Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Pullback
variable {X Y : Scheme.{0}} (i : X ⟶ Y) {A B : Y.Modules} {C D : X.Modules}
    (φ : (Scheme.Modules.pullback i).obj A ⟶ C) {U V : Y.Opens}

open CategoryTheory.MonoidalCategory
local instance (W : Scheme.{0}) : MonoidalCategory W.Modules :=
  Stacks.PullbackGradedAlgebra.monoidalCategory W.toRingedSpace
variable (ψ : (Scheme.Modules.pullback i).obj B ⟶ D)

def tensorMap : (Scheme.Modules.pullback i).obj (tensor A B) ⟶ tensor C D :=
  Stacks.PullbackTensorCoherence.pullbackTensorComparison i.toLRSHom.toShHom A B ≫
    (φ ⊗ₘ ψ)

theorem tensorMap_tmul (s : Γ(A,U)) (t : Γ(B,U)) :
    sectionMap i (tensorMap i φ ψ) U (tmul A B s t) =
      tmul C D (sectionMap i φ U s) (sectionMap i ψ U t) := by
  refine (congrArg ((φ ⊗ₘ ψ).val.app (op (i ⁻¹ᵁ U)))
    (Stacks.PullbackTensorCoherence.pullbackTensorComparison_pullbackUnit
      i.toLRSHom.toShHom A B (op U) s t)).trans ?_
  exact Stacks.PullbackTensorCoherence.tensorHom_tmul (Z := X.toRingedSpace)
    φ ψ (op (i ⁻¹ᵁ U)) _ _

end Pullback

end NcCubic.Paper.Log.Sections
