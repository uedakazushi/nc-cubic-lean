/- Component dimension verification using the actual quotient stacks
of the projective parameter schemes. The two models give canonically
homeomorphic point spaces and the same dimension calculation. -/
module
public import NcCubic.PaperRelativePGLChart
public import NcCubic.PaperRelativePGLStacks
public import NcCubic.PaperRelativePGLUnramified
public import NcCubic.StackQuotientHomeo
public import NcCubic.StackQuotientPair

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions
attribute [local instance] StackQuotient.Suitable.pointTopology
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
set_option maxHeartbeats 650000

theorem source_smooth (hN : 0 < N) {U : Over Base} (a : PointAction (object N) U) :
    Smooth a.groupoid.source.left := by
  have := source_dimension hN a
  exact SmoothOfRelativeDimension.smooth (N^2-1) _

theorem cubic_absolute (hN : 0 < N) :
    Unramified (absolutePair (projectiveAction hN).groupoid) :=
  absolute_unramified _ (source_smooth hN (projectiveAction hN)) (cubic_unramified hN)

theorem pair_absolute (hN : 0 < N) :
    Unramified (absolutePair (projectivePairAction hN).groupoid) :=
  absolute_unramified _ (source_smooth hN (projectivePairAction hN)) (pair_unramified hN)

namespace Supports
variable (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (v : Suitable C (cubicPresentation hN))

def pairHomeo : u.points ≃ₜ s.pair.points :=
  u.homeo.symm.trans (((pairFraming hN).orbits (pairCoordinates hN)).trans s.pair.homeo)

def cubicHomeo : v.points ≃ₜ s.cubic.points :=
  v.homeo.symm.trans (((baseFraming hN).orbits (baseCoordinates hN)).trans s.cubic.homeo)

theorem pairHomeo_atlas (x : (Total hN).left) :
    s.pairHomeo u (u.atlas x) = s.pair.atlas ((pairMap hN).left x) := by
  exact congrArg (fun t => s.pair.homeo ((pairFraming hN).orbits (pairCoordinates hN) t))
    (u.homeo.symm_apply_apply (proj (pairPresentation hN) x))

theorem cubicHomeo_atlas (x : (BaseSpace hN).left) :
    s.cubicHomeo v (v.atlas x) = s.cubic.atlas ((baseMap hN).left x) := by
  exact congrArg (fun t => s.cubic.homeo ((baseFraming hN).orbits (baseCoordinates hN) t))
    (v.homeo.symm_apply_apply (proj (cubicPresentation hN) x))

theorem component_dimensions (h3 : 3 ≤ N) :
    ∃ e : Index N ≃ irreducibleComponents s.pair.points,
      (∀ i, (e i).val = closure (s.pair.atlas '' rankPiece hN i) ∧
        s.pair.atlas ⁻¹' (e i).val = (components hN h3 i).val ∧
        topologicalKrullDim (s.pair.atlas ⁻¹' (e i).val) =
          (projectiveDimension N (count i) : WithBot ℕ∞) ∧
        (projectiveDimension N (count i) : ℤ) - ((N^2 - 1 : ℕ) : ℤ) =
          relativeDim N (count i)) ∧
      Nat.card (irreducibleComponents s.pair.points) = N / 3 ∧
      Nat.card (irreducibleComponents
        (s.pair.atlas '' (frameProjection hN '' nonzero N))) = N / 3 :=
  chart_components hN _ (s.pair.atlas_chart (source_smooth hN (projectivePairAction hN))) h3

end Supports
end NcCubic.Paper.RelativePGL
