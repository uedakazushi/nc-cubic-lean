/- Fermat components on the actual orbit space of the presentation. -/
module
public import NcCubic.PaperFixedQuotient
public import NcCubic.PaperFermatStackCounts

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open ProjectiveAut
variable {N : ℕ} (hN : 5 ≤ N)

abbrev space := Orbit (equation N) (show 0 < N by omega)

abbrev orbitPoint : PrimeSpectrum (Fixed N) → space hN :=
  proj (equation N) (show 0 < N by omega)

abbrev puncturedSpace : Set (space hN) := nonzero hN (orbitPoint hN)

theorem orbitPoint_eq (x y : PrimeSpectrum (Fixed N)) :
    orbitPoint hN x = orbitPoint hN y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y :=
  proj_eq (equation N) (show 0 < N by omega) x y

def spaceEquiv : irreducibleComponents (space hN) ≃ Shapes N :=
  quotientEquiv hN (orbitPoint hN) (proj_quotient (equation N) (show 0 < N by omega)) (orbitPoint_eq hN)

def puncturedSpaceEquiv : irreducibleComponents (puncturedSpace hN) ≃ Shapes N :=
  nonzeroEquiv hN (orbitPoint hN) (proj_quotient (equation N) (show 0 < N by omega)) (orbitPoint_eq hN)

theorem orbitPoint_open : IsOpen (puncturedSpace hN) :=
  nonzero_open hN (orbitPoint hN) (proj_quotient (equation N) (show 0 < N by omega)) (orbitPoint_eq hN)

theorem space_count : (Nat.card (irreducibleComponents (space hN)) : ℂ) = series.coeff N :=
  generating hN (orbitPoint hN) (proj_quotient (equation N) (show 0 < N by omega)) (orbitPoint_eq hN)

theorem puncturedSpace_count :
    Nat.card (irreducibleComponents (puncturedSpace hN)) =
      Nat.card (irreducibleComponents (space hN)) :=
  count_nonzero hN (orbitPoint hN) (proj_quotient (equation N) (show 0 < N by omega)) (orbitPoint_eq hN)

end NcCubic.Paper.Fermat.Symmetry
