/- Correcting one section after inflating the transition denominators. -/
module
public import NcCubic.PolarDepthRepair
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} {L : Stage D k}
variable {b : Bool} {a : ι} {p : S N} {w : ι → S N} {d : ι → ι → S N}
set_option maxHeartbeats 550000

theorem Writes.lift (H : L.Writes b a l p w d) (hl : 0 < l) (h : L.Recorded b d 0) :
    ∃ w' d', L.inflate.Writes b a (l+1) p w' d' := by
  obtain ⟨v,hv⟩ := h.zero
  choose u hu using fun i => Ideal.Quotient.mk_surjective (v i)
  let y (i : ι) := L.s i ^ 2 * w i - F.form ^ l * u i
  refine ⟨y,L.inflate.written b a p y ?_ ?_⟩
  · intro i
    have hf : red F.form (F.form^l) = 0 := (zero_iff _ _).mpr (dvd_pow_self _ hl.ne')
    rw [L.U_inflate]
    unfold y
    rw [map_sub,map_mul,H.initial,map_mul _ (F.form^l),hf,zero_mul,sub_zero,← map_mul]
    apply congrArg _
    ring
  · intro i j
    rw [L.T_inflate]
    change red (F.form ^ (l+1)) _ = red (F.form ^ (l+1)) ((L.s j ^ 3)^2 * y i)
    refine next (u := L.s i^2 * L.s j^4 * d i j -
      L.s i^2 * L.s j^2 * L.T b i j * u j + L.s j^6 * u i) ?_ ?_
    · unfold y
      linear_combination L.s i^2 * L.s j^4 * H.error i j
    · have he := hv i j
      simp only [map_mul,map_add,map_sub,red,hu] at he ⊢
      exact he

end NcCubic.Paper.Polar.Formal.Stage
