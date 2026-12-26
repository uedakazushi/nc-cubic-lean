/- A-v66, Theorem ci-poisson-existence. Both existence assertions
use actual global tangent bivectors. Jacobi is tested on functions
on every open of the projective complete intersection. -/
module
public import NcCubic.PaperCINecessary
public import NcCubic.PaperCIRelative
public import NcCubic.Geometry.GeometricConverse
import Mathlib.Tactic.TFAE

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry Geometry LowTwist

namespace CIJacobian
variable {r n : ℕ} (Z : Variety r n)

theorem sufficient (hn : 3 ≤ n) (hs : Adjunction.excess Z ≤ 2) :
    ∃ π : AlgebraicBivector Z.proj, π ≠ 0 ∧ BivectorSatisfiesJacobi Z.proj π := by
  obtain ⟨P⟩ := solution Z hn hs
  let : Smooth Z.proj := Z.smooth
  obtain ⟨π,hπ,hJ,_⟩ := GeometricConverse.exists_bivector_of_relativePoisson_of_duality
    Z.proj (smoothBivectorDualityIso Z.proj) (smoothBivectorDualityIso_unit Z.proj)
    P.data.glued P.relative P.data_nonzero
  exact ⟨π,hπ,hJ⟩

end CIJacobian

def CIStatement : Prop :=
  ∀ (r n : ℕ) (Z : Variety r n), 3 ≤ n → (∀ d ∈ Z.degrees, 2 ≤ d) →
    List.TFAE [
      (∃ π : AlgebraicBivector Z.proj, π ≠ 0),
      (∃ π : AlgebraicBivector Z.proj, π ≠ 0 ∧ BivectorSatisfiesJacobi Z.proj π),
      Z.degrees = [] ∨ Z.degrees = [2] ∨ Z.degrees = [3] ∨ Z.degrees = [2,2]]

theorem cI : CIStatement := by
  intro r n Z hn hd
  tfae_have 2 → 1 := fun ⟨π,hπ,_⟩ => ⟨π,hπ⟩
  tfae_have 1 → 3 := fun ⟨π,hπ⟩ => Adjunction.necessary Z hn hd π hπ
  tfae_have 3 → 2 := fun h => CIJacobian.sufficient Z hn ((Adjunction.degree_test Z hd).mpr h)
  tfae_finish

end NcCubic.Paper
