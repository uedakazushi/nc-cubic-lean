/- The relative representation theorem for global projective
bivectors, with no reducedness or flatness assumption on the base. -/
module
public import NcCubic.PaperFamilyGlobalLift
public import NcCubic.PaperFamilyDescent
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial Equation JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A] {F : Equation N A}

theorem Readout.local_exists {T : TripleForm N A} (hT : Readout F.form T) (i : Fin N) :
    ∃ B : Biderivation F i, ∀ a b c, F.chart i (T a b c) = B.output a b c := by
  let Q := fun a b => F.chart i (T i a b)
  have hs (a b : Fin N) : Q b a = -Q a b := by
    simp only [Q,hT.alt.last i a b,map_neg]
  have hv (a : Fin N) : Q i a = 0 := by
    have h : T i i a = 0 := two_cancel (hT.alt.first i i a)
    simp [Q,h]
  have ht (a : Fin N) : direction (F.chart i) (Q a) F.form = 0 := by
    have he := F.chart_eq_zero_of_dvd i (hT.tangent i a)
    simp only [gradientContract3,map_sum,map_mul,← hT.alt.cycle _ i a] at he
    simp only [direction,Q]
    simpa only [mul_comm] using he
  obtain ⟨B,hB⟩ := Biderivation.exists_of_entries Q hs hv ht
  refine ⟨B,fun a b c => ?_⟩
  have he := F.chart_eq_zero_of_dvd i (hT.wedge i a b c)
  simp only [eulerWedge3,map_sub,map_add,map_mul,F.chart_self,one_mul] at he
  simp only [Biderivation.output,hB,Q]
  linear_combination he

theorem Readout.exists_bivector {T : TripleForm N A} (hT : Readout F.form T) :
    ∃ B : Bivector F, Encodes T B := by
  choose b hb using hT.local_exists
  have hc : Compatible b := by
    intro R _ r hr i j a c z w hz hw
    rw [← hb,← (b j).output_self,← hb]
    exact F.glues_section (hT.degree j a c) r hr i j z w hz hw
  exact ⟨⟨b,hc⟩,hb⟩

namespace Equation

variable (F)

def output (P : Exterior N A) : TripleForm N A := eulerWedge2 (F.contract P)

theorem output_readout (P : Exterior N A) : Readout F.form (F.output P) :=
  (F.contract_horizontal P).readout F.homogeneous

def bivector (P : Exterior N A) : Bivector F :=
  (F.output_readout P).exists_bivector.choose

theorem encodes_bivector (P : Exterior N A) : Encodes (F.output P) (F.bivector P) :=
  (F.output_readout P).exists_bivector.choose_spec

theorem bivector_bijective (hN : 5 ≤ N) : Function.Bijective F.bivector := by
  constructor
  · intro P Q h
    apply F.readout_injective hN
    intro a b c
    change F.form ∣ F.output P a b c - F.output Q a b c
    rw [F.chart_eq_iff (by omega) ((F.output_readout P).degree a b c)
      ((F.output_readout Q).degree a b c)]
    intro i
    rw [F.encodes_bivector P i,F.encodes_bivector Q i,h]
  · intro B
    obtain ⟨T,hT,he⟩ := B.lift (by omega)
    obtain ⟨P,hP⟩ := F.readout_exists hN T hT
    refine ⟨P,Bivector.ext fun i a b => ?_⟩
    have hh := (F.chart_eq_iff (by omega) (hT.degree i a b)
      ((F.output_readout P).degree i a b)).mp (hP i a b) i
    rw [← (F.encodes_bivector P).entry,← he.entry,hh]

def representation (hN : 5 ≤ N) : Exterior N A ≃ Bivector F :=
  Equiv.ofBijective F.bivector (F.bivector_bijective hN)

end Equation
end NcCubic.Paper.Family
