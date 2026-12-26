/- The defect of a transition law is a scalar 2-cocycle.
This is the associativity calculation before any choice of correction. -/
module
public import NcCubic.PolarDepthAtlas
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} (L : Stage D k)
set_option maxHeartbeats 600000

structure Defect where
  b : ι → ι → ι → S N
  homogeneous : ∀ i j l, (b i j l).IsHomogeneous (4*L.E-3*k)
  formula : ∀ i j l, L.g i j * L.g j l - L.s j ^ 2 * L.g i l = F.form^k * b i j l

theorem has_defect : Nonempty L.Defect := by
  have h (i j l : ι) : red (F.form ^ k) (L.g i j * L.g j l - L.s j ^ 2 * L.g i l) = 0 := by
    rw [map_sub,L.transition,sub_self]
  have hm (i j l : ι) :
      (L.g i j * L.g j l - L.s j ^ 2 * L.g i l).IsHomogeneous (4*L.E) := by
    rw [show 4*L.E = 2*L.E+2*L.E by omega]
    apply ((L.hg i j).mul (L.hg j l)).sub
    exact (show (L.s j ^ 2).IsHomogeneous (2*L.E) by rw [mul_comm]; exact (L.hs j).pow 2).mul
      (L.hg i l)
  choose b hb he using fun i j l =>
    homogeneous_quotient (F.homogeneous.pow k) (hm i j l)
      (by have := L.large; omega) (h i j l)
  exact ⟨⟨b,hb,he⟩⟩

namespace Defect
variable {L} (B : L.Defect)

theorem assoc (i j l m : ι) :
    L.g i j * B.b j l m = L.s j ^ 2 * B.b i l m - L.s l ^ 2 * B.b i j m +
      B.b i j l * L.g l m := by
  apply mul_left_cancel₀ (pow_ne_zero k D.nonzero)
  linear_combination
    -(L.g i j) * B.formula j l m + L.s j ^ 2 * B.formula i l m -
      L.s l ^ 2 * B.formula i j m + L.g l m * B.formula i j l

abbrev error (i j l : ι) := B.b i j l * L.g l i

theorem error_degree (i j l : ι) :
    (B.error i j l).IsHomogeneous (2*L.E + (4*L.E-3*k)) := by
  rw [add_comm]
  exact (B.homogeneous i j l).mul (L.hg l i)

theorem cocycle (hk : 0 < k) (i j l m : ι) :
    red F.form (L.s i ^ 2) • red F.form (B.error j l m) =
      red F.form (L.s j ^ 2) • red F.form (B.error i l m) -
        red F.form (L.s l ^ 2) • red F.form (B.error i j m) +
          red F.form (L.s m ^ 2) • red F.form (B.error i j l) := by
  have h := congrArg (red F.form) (B.assoc i j l m)
  simp only [error,map_add,map_sub,map_pow,map_mul,smul_eq_mul] at h ⊢
  linear_combination
    red F.form (L.g m i) * h - red F.form (B.b j l m) * L.mod_transition hk m i j +
      red F.form (B.b i j l) * L.mod_transition hk l m i

end Defect
end NcCubic.Paper.Polar.Formal.Stage
