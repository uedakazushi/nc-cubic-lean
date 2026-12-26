/- The nonzero-weight members are Zariski dense in the component.
Specify their actual points and the uniqueness of the component
passing through the point with both weights one. -/
module

public import NcCubic.PaperNonellipticComponent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial PrimeSpectrum

variable (ε : Kind)

def atMember (w : Fin 2 → ℂ) : Fixed ε →ₐ[ℂ] ℂ := (aeval w).comp (restrict ε)

theorem atMember_mk (w : Fin 2 → ℂ) (p : Param) :
    atMember ε w (Ideal.Quotient.mk (poissonIdeal ε) p) = atPoint (planeMap w) p := by
  rw [atPoint_planeMap]
  rfl

theorem atMember_sum : atMember ε ![1,1] = atSum ε := by
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact atMember_mk ε _ p

theorem componentEquiv_mk (x : Fixed ε) :
    componentEquiv ε (Ideal.Quotient.mk (component ε) x) = restrict ε x := rfl

def planePoint (w : Fin 2 → ℂ) : PrimeSpectrum (Fixed ε) :=
  ⟨RingHom.ker (atMember ε w).toRingHom, RingHom.ker_isPrime _⟩

def active : Set (PrimeSpectrum (Fixed ε)) :=
  planePoint ε '' {w | ∀ s, w s ≠ 0}

theorem active_vanishing : vanishingIdeal (active ε) = component ε := by
  ext p
  rw [mem_vanishingIdeal]
  constructor
  · intro h
    change restrict ε p = 0
    have he : restrict ε p * X 0 * X 1 = 0 := by
      apply MvPolynomial.funext
      intro w
      simp only [map_mul, eval_X, map_zero]
      by_cases hw : ∀ s, w s ≠ 0
      · have hx : aeval w (restrict ε p) = 0 := h (planePoint ε w) ⟨w,hw,rfl⟩
        rw [← aeval_eq_eval, hx, zero_mul, zero_mul]
      · push Not at hw
        obtain ⟨i,hi⟩ := hw
        fin_cases i <;> simp_all only [Fin.zero_eta, Fin.mk_one, zero_mul, mul_zero]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (X_ne_zero _))).resolve_right
      (X_ne_zero _)
  · rintro h _ ⟨w,_,rfl⟩
    change restrict ε p = 0 at h
    change aeval w (restrict ε p) = 0
    rw [h, map_zero]

theorem active_closure : closure (active ε) = zeroLocus (component ε : Set (Fixed ε)) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, active_vanishing]

theorem active_component :
    closure (active ε) ∈ irreducibleComponents (PrimeSpectrum (Fixed ε)) := by
  rw [active_closure, zeroLocus_ideal_mem_irreducibleComponents,
    Ideal.IsPrime.radical (inferInstance : (component ε).IsPrime)]
  exact component_minimal ε

theorem unique_component (I : Ideal (Fixed ε)) (hI : I ∈ minimalPrimes (Fixed ε))
    (h : I ≤ sumPoint ε) : I = component ε := by
  obtain ⟨D,hD,hx⟩ := component_denominator ε
  have hc : component ε ≤ I := by
    intro x hx'
    have h0 : D*x ∈ I := (hx x hx').symm ▸ I.zero_mem
    exact (hI.1.1.mem_or_mem h0).resolve_left (fun hd => hD (h hd))
  exact le_antisymm (hI.2 (component_minimal ε).1 hc) hc

end NcCubic.Paper.Nonelliptic
