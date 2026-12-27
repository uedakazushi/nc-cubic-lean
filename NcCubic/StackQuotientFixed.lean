/- The map of fixed components is induced by the image under the
atlas. The same chart transports the punctured Fermat count. -/
module
public import NcCubic.StackQuotientChart
public import NcCubic.PaperFixedQuotient
public import NcCubic.PaperFermatStackCounts

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry StackQuotient
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ} {Y : Type*} [TopologicalSpace Y]

namespace ProjectiveAut
open Family
variable (F : Equation N ℂ) (hN : 0 < N) (q : (Poisson F).left → Y)
  (h : Chart (presentation F hN) q)
include h

theorem chart_eq (x y : (Poisson F).left) :
    q x = q y ↔ ∃ g, underlying F hN g x = y :=
  (h.fibres_iff x y).trans (proj_eq F hN x y)

def chartComponents (h : Chart (presentation F hN) q) :
    Quotient (ComponentOrbit.orbit (underlying F hN)) ≃ irreducibleComponents Y :=
  have := noetherian F
  ComponentOrbit.equiv _ q (ComponentOrbit.saturation_of_fibres _ q (chart_eq F hN q h))
    h.quotient

theorem chartComponents_image (Z : irreducibleComponents (Poisson F).left) :
    (chartComponents F hN q h ⟦Z⟧).val = q '' Z.val := rfl

end ProjectiveAut

namespace Fermat.Symmetry
open ProjectiveAut
variable (hN : 5 ≤ N) (q : PrimeSpectrum (Fixed N) → Y)
  (h : Chart (presentation (equation N) (show 0 < N by omega)) q)
include h

theorem chart_counts :
    Nonempty (irreducibleComponents Y ≃ Shapes N) ∧
    (Nat.card (irreducibleComponents Y) : ℂ) = series.coeff N ∧
    IsOpen (nonzero hN q) ∧ q ⁻¹' nonzero hN q = punctured hN ∧
    Nonempty (irreducibleComponents (nonzero hN q) ≃ Shapes N) ∧
    Nat.card (irreducibleComponents (nonzero hN q)) = Nat.card (irreducibleComponents Y) := by
  have he := chart_eq (equation N) (show 0 < N by omega) q h
  exact ⟨⟨quotientEquiv hN q h.quotient he⟩, generating hN q h.quotient he,
    nonzero_open hN q h.quotient he, preimage_nonzero hN q he,
    ⟨nonzeroEquiv hN q h.quotient he⟩, count_nonzero hN q h.quotient he⟩

end Fermat.Symmetry
end NcCubic.Paper
