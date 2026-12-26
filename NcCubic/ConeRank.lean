/- Point rank of the full pairing on the polynomial algebra. -/
module
public import NcCubic.BracketRank
public import NcCubic.NormalCoordinates

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open MvPolynomial Matrix BracketRank

variable {N : ℕ}

def conePairing (F : CubicPolynomial N) (P : Trivector N) (z : CoordinateSpace N)
    (g h : CubicPolynomial N) := eval z (bracketFromCoefficients (contractionCoefficients F P) g h)

theorem cone_rank (F : CubicPolynomial N) (P : Trivector N) (z : CoordinateSpace N) :
    HasRank (conePairing F P z) (coneMatrix F P z).rank := by
  apply hasRank_of_generators _ (x := X)
  · intro g h
    rw [conePairing, conePairing, bracket_skew _ (contraction_skew F P), map_neg]
  · apply span_of_polynomial _ _ (RingHom.id _) Function.surjective_id id (fun _ => rfl) (eval z)
    · intro g c
      simp only [RingHom.id_apply, conePairing, bracket_constant_right, map_zero]
    · intro g h a
      rw [conePairing, bracket_add_right, map_add]
      rfl
    · intro g h a
      simp only [conePairing, bracket_leibniz_right, map_add, map_mul]
      ring
  · congr 1
    ext i j
    exact congrArg (eval z) (JacobiCriterion.bracket_coordinates _ j i)

end NcCubic.BlockRank
