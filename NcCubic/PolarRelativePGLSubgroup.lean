/- The closed immersion of geometric stabilizers is the inclusion
of the subgroup fixing the tensor. This holds on every test scheme
over the given field, without a reducedness hypothesis. -/
module
public import NcCubic.PolarRelativePGLGeometric
public import NcCubic.PolarRelativeIsotropyAction

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false


open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective

variable {N : ℕ} [NeZero N] (hN : 0 < N) {K : Type} [Field K] [Algebra ℂ K]

open Geometric
variable {D : Over Base} (x : affine K ⟶ Pairs N) (u : D ⟶ affine K)

theorem geometric_inclusion :
    ∃ h : Geometric.fixes (projectivePairAction hN) x u ≤
        Geometric.fixes (projectiveAction hN) (x ≫ forgetPairs N) u,
    ∀ z : Sections (projectivePairAction hN) x u,
      Geometric.equiv (projectiveAction hN) (x ≫ forgetPairs N) u
        (onSections (forgetProjective hN) x u z) =
      Subgroup.inclusion h (Geometric.equiv (projectivePairAction hN) x u z) :=
  ⟨fixes_le (forgetProjective hN) x u rfl,induced_inclusion (forgetProjective hN) x u rfl⟩

end Projective
end NcCubic.Paper.RelativeFibre
