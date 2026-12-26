/- Simultaneously clear denominators of finitely many coordinates in
the local ring, preserving the common line and its generating property. -/
module
public import NcCubic.PolarBaseLocus
public import NcCubic.PolarSelection
public import Mathlib.RingTheory.Localization.Integer

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open MvPolynomial Family LinearAction
set_option maxHeartbeats 450000

variable {N : ℕ} (F : Equation N ℂ)

theorem parallel_of_germ [IsDomain (Cone F)] {p q : Tuple N}
    (h : Parallel (germ F p) (germ F q)) : Parallel (reduce F p) (reduce F q) := by
  intro i j
  apply inj F
  rw [map_mul,map_mul]
  exact h i j

theorem clear_coordinates (v : Fin N → Local F) :
    ∃ (t : Local F) (q : Tuple N), IsUnit t ∧ germ F q = t • v := by
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (vertex F).primeCompl v
  have hl (i : Fin N) : ∃ p : CubicPolynomial N, localForm F p = loc F s.val * v i := by
    obtain ⟨a,ha⟩ := hs i
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Algebra.smul_def] at ha
    exact ⟨p,ha⟩
  choose q hq using hl
  exact ⟨loc F s.val,q,IsLocalization.map_units (Local F) s,funext hq⟩

theorem clear_free [IsDomain (Cone F)] {p : Tuple N} {v : Fin N → Local F}
    (hv : FreeAway (m F) v) (h : Parallel (germ F p) v) :
    ∃ q, FreeAway (m F) (germ F q) ∧ Parallel (reduce F p) (reduce F q) := by
  obtain ⟨t,q,ht,he⟩ := clear_coordinates F v
  refine ⟨q,he.symm ▸ hv.scale ht,parallel_of_germ F ?_⟩
  rw [he]
  exact h.smul t

end NcCubic.Paper.Polar
