/- A smooth cubic threefold showing why the full block rank condition
matters in the openness assertion for RegularAt. On the punctured cone
the Euler direction can leave the image of sharp at a rank drop. -/
module
public import NcCubic.GenericRank
public import Mathlib.Analysis.Complex.Basic
import NcCubic.PolynomialBlocks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public noncomputable section
namespace NcCubic.BlockRank.EulerExample
open MvPolynomial Matrix
open scoped Classical
set_option maxHeartbeats 550000
local notation "I" => BlockIndex 1 2
local notation "a₀" => (Sum.inl ((0 : Fin 1), (0 : Fin 3)) : I)
local notation "a₁" => (Sum.inl ((0 : Fin 1), (1 : Fin 3)) : I)
local notation "a₂" => (Sum.inl ((0 : Fin 1), (2 : Fin 3)) : I)
local notation "u" => (Sum.inr (0 : Fin 2) : I)
local notation "v" => (Sum.inr (1 : Fin 2) : I)

/-- One active block and the two central coordinates u, v. -/
def cubic : Poly 1 2 :=
  X a₀ ^ 2 * X a₁ + X a₁ ^ 2 * X u + X a₂ ^ 3 + X u ^ 3 + X v ^ 3

theorem homogeneous : cubic.IsHomogeneous 3 :=
  ((((((isHomogeneous_X _ _).pow 2).mul (isHomogeneous_X _ _)).add
      (((isHomogeneous_X _ _).pow 2).mul (isHomogeneous_X _ _))).add
      ((isHomogeneous_X _ _).pow 3)).add ((isHomogeneous_X _ _).pow 3)).add
      ((isHomogeneous_X _ _).pow 3)

theorem block_decomposition :
    ∃ f : Potentials 1 2, (∀ s, (f s).IsHomogeneous 3) ∧ cubic = ∑ s, part f s :=
  PolynomialBlocks.decomposition_of_mixed_derivatives (by decide) cubic homogeneous
    (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))

theorem gradient (x : Space 1 2) :
    eval x (pderiv a₀ cubic) = 2 * x a₀ * x a₁ ∧
    eval x (pderiv a₁ cubic) = x a₀^2 + 2 * x a₁ * x u ∧
    eval x (pderiv a₂ cubic) = 3 * x a₂^2 ∧
    eval x (pderiv u cubic) = x a₁^2 + 3 * x u^2 ∧
    eval x (pderiv v cubic) = 3 * x v^2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cubic, pderiv_X] <;> ring

/-- The gradient criterion for smoothness away from the vertex. -/
theorem isolated (x : Space 1 2) (h : ∀ i, eval x (pderiv i cubic) = 0) : x = 0 := by
  have H := gradient x
  simp only [h] at H
  obtain ⟨ha, hb, hc, hu, hv⟩ := H
  have hc' : x a₂ = 0 := by simpa using hc.symm
  have hv' : x v = 0 := by simpa using hv.symm
  have hb' : x a₁ = 0 := by
    by_contra hx
    have ha' : x a₀ = 0 := by simpa [hx] using ha.symm
    have hu' : x u = 0 := by simpa [hx, ha'] using hb.symm
    simpa [hu', hx] using hu.symm
  have ha' : x a₀ = 0 := by simpa [hb'] using hb.symm
  have hu' : x u = 0 := by simpa [hb'] using hu.symm
  funext i
  rcases i with ⟨s, j⟩ | j
  · fin_cases s
    fin_cases j
    · exact ha'
    · exact hb'
    · exact hc'
  · fin_cases j
    · exact hu'
    · exact hv'

/-- A polynomial curve through a point of zero block rank. -/
def z (t : ℂ) : Space 1 2 := extend (fun _ => ![t^3, 1, -t^2])

theorem on_cubic (t : ℂ) : eval (z t) cubic = 0 ∧ z t ≠ 0 := by
  constructor
  · simp [cubic, z, extend]
    ring
  · intro h
    have q := congrFun h a₁
    simp [z, extend] at q

theorem gradient_on_curve (t : ℂ) :
    grad cubic (z t) 0 = ![2 * t^3, t^6, 3 * t^4] := by
  obtain ⟨h0, h1, h2, _, _⟩ := gradient (z t)
  funext i
  fin_cases i
  · change eval (z t) (pderiv a₀ cubic) = 2 * t^3
    rw [h0]
    simp [z, extend]
  · change eval (z t) (pderiv a₁ cubic) = t^6
    rw [h1]
    simp [z, extend]
    ring
  · change eval (z t) (pderiv a₂ cubic) = 3 * t^4
    rw [h2]
    simp [z, extend]
    ring

theorem grad_zero_iff (t : ℂ) (s : Fin 1) : grad cubic (z t) s = 0 ↔ t = 0 := by
  rw [Subsingleton.elim s (0 : Fin 1), gradient_on_curve]
  constructor
  · intro h
    simpa using congrFun h 1
  · rintro rfl
    funext i
    fin_cases i <;> simp

theorem rank_on_curve (t : ℂ) :
    Module.finrank ℂ (sharp 2 (grad cubic (z t))).range = if t = 0 then 0 else 2 := by
  rw [rank_sharp]
  by_cases ht : t = 0 <;> simp [grad_zero_iff, ht]

/-- For nonzero t the radial vector lies in the two-dimensional image.
At zero the block gradient vanishes while the vector is still nonzero. -/
theorem mem_range_iff (t : ℂ) : z t ∈ (sharp 2 (grad cubic (z t))).range ↔ t ≠ 0 := by
  rw [mem_sharp_range]
  constructor
  · intro h ht
    have hb := h.2 0
    rw [ite_eq_left ((grad_zero_iff _ _).mpr ht)] at hb
    have h' := congrFun hb 1
    simp [block, z, extend] at h'
  · intro ht
    refine ⟨fun _ => rfl, fun s => ?_⟩
    rw [ite_eq_right (mt (grad_zero_iff _ _).mp ht), Subsingleton.elim s (0 : Fin 1),
      gradient_on_curve]
    simp [dotProduct, Fin.sum_univ_three, block, z, extend]
    ring

abbrev PuncturedCone := {x : Space 1 2 // eval x cubic = 0 ∧ x ≠ 0}

def curve (t : ℂ) : PuncturedCone := ⟨z t, on_cubic t⟩

theorem continuous_curve : Continuous curve := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  rcases i with ⟨s, j⟩ | j
  · fin_cases j <;> simp [z, extend] <;> fun_prop
  · exact continuous_const

/-- Nonmembership alone fails to be open even in the ordinary topology. -/
theorem not_isOpen :
    ¬IsOpen {x : PuncturedCone | x.val ∉ (sharp 2 (grad cubic x.val)).range} := by
  intro h
  have ho := h.preimage continuous_curve
  have e : curve ⁻¹' {x : PuncturedCone | x.val ∉ (sharp 2 (grad cubic x.val)).range} = {0} := by
    ext t
    change z t ∉ (sharp 2 (grad cubic (z t))).range ↔ t = 0
    simp only [mem_range_iff, not_ne_iff]
  rw [e] at ho
  exact not_isOpen_singleton (0 : ℂ) ho

/-- The Euler direction is outside at z(0), but no principal open
neighbourhood there, even relative to the punctured cubic, keeps it outside.
This also excludes neighbourhoods given by a homogeneous polynomial. -/
theorem no_principal_open :
    z 0 ∉ (sharp 2 (grad cubic (z 0))).range ∧
    ∀ D : Poly 1 2, eval (z 0) D ≠ 0 →
      ∃ x : Space 1 2, eval x cubic = 0 ∧ x ≠ 0 ∧ eval x D ≠ 0 ∧
        x ∈ (sharp 2 (grad cubic x)).range := by
  refine ⟨fun h => (mem_range_iff 0).mp h rfl, ?_⟩
  intro D hD
  have hc : Continuous z := continuous_subtype_val.comp continuous_curve
  have ho : IsOpen {t : ℂ | eval (z t) D ≠ 0} := isOpen_ne.preimage ((continuous_eval D).comp hc)
  obtain ⟨t, ht, hne⟩ := Filter.Eventually.exists
    ((ho.eventually_mem hD).filter_mono nhdsWithin_le_nhds |>.and
      (show ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, t ≠ 0 from self_mem_nhdsWithin))
  exact ⟨z t, (on_cubic t).1, (on_cubic t).2, ht, (mem_range_iff t).mpr hne⟩

end NcCubic.BlockRank.EulerExample
