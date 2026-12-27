/- The rank stratification on the space of points of the fppf quotient
stack of pairs. The chart is the canonical map into the stackification. -/
module
public import NcCubic.StackQuotientHomeo
public import NcCubic.PaperRelativeSchemeChartStrata

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeStack
open AlgebraicGeometry StackQuotient Relative RelativeScheme
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} [NeZero N] {C : BigFppfSite.{0}} (hN : 0 < N)
    (H : Suitable C (pairPresentation hN))

def toStack : total N → H.points := H.atlas ∘ (space hN).symm

theorem chart : Chart (pairPresentation hN) H.atlas :=
  H.atlas_chart (source_smooth hN (pairAction hN))

theorem atlas : Atlas (toStack hN H) := chart_atlas hN H.atlas (chart hN H)

def rankPiece (i : Index N) : Set H.points := toStack hN H '' piece i

def punctured : Set H.points := toStack hN H '' nonzero N

theorem punctured_open : IsOpen (punctured hN H) :=
  (atlas hN H).openMap _ (nonzero_open _)

theorem punctured_preimage : toStack hN H ⁻¹' punctured hN H = nonzero N :=
  (atlas hN H).zero

def classify (h3 : 3 ≤ N) : Index N ≃ irreducibleComponents H.points :=
  (atlas hN H).classify h3

def restricted (h3 : 3 ≤ N) : Index N ≃ irreducibleComponents (punctured hN H) :=
  (atlas hN H).classify_nonzero h3

theorem restrict_val (h3 : 3 ≤ N) (i : Index N) :
    (restricted hN H h3 i).val = Subtype.val ⁻¹' (classify hN H h3 i).val := rfl

theorem stratum (h3 : 3 ≤ N) (i : Index N) :
    IsLocallyClosed (rankPiece hN H i) ∧ IsIrreducible (rankPiece hN H i) ∧
    toStack hN H ⁻¹' rankPiece hN H i = piece i ∧
    closure (rankPiece hN H i) = (classify hN H h3 i).val :=
  chart_stratum hN H.atlas (chart hN H) h3 i

theorem rankPiece_nonzero (i : Index N) : rankPiece hN H i ⊆ punctured hN H :=
  Set.image_mono (piece_nonzero i)

theorem closure_preimage (h3 : 3 ≤ N) (i : Index N) :
    toStack hN H ⁻¹' (classify hN H h3 i).val = component i :=
  (atlas hN H).classify_preimage h3 i

theorem cardinalities (h3 : 3 ≤ N) :
    Nat.card (irreducibleComponents H.points) = N / 3 ∧
    Nat.card (irreducibleComponents (punctured hN H)) = N / 3 :=
  ⟨(atlas hN H).count_all h3, (atlas hN H).count_nonzero h3⟩

end NcCubic.Paper.RelativeStack
