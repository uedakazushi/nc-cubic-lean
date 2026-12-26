/- The vanishing of all two-by-two Jacobian minors is equivalent to
nonsmoothness on every chart. Its reduction is exactly the Poisson
zero scheme, a disjoint union of the two embedded plane cubics. -/
module

public import NcCubic.PaperEllipticCurves
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory
open Degeneracy hiding equation partials
open DegeneracySupport
open Scheme.IdealSheafData (eq_vanishingIdeal_of_isReduced_subscheme vanishingIdeal_support
  vanishingIdeal_sup isReduced_subscheme_vanishingIdeal)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

theorem delta_top : delta (planes hg) = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  refine eq_bot_iff.mpr ?_
  intro x hx
  let _ := x.isPrime
  have hu := center_zero (residue x)
  exact (not_all_zero x hu (fun t => off_of_critical (planes hg) _ hu t
    ((mem_delta (planes hg) x).mp hx t))).elim

theorem zero_eq : rankIdeal hg 0 = ⨅ s, E hg s := by
  rw [rankIdeal,restricted_zero,DegeneracySupport.residual,delta_top hg,sup_top_eq,top_inf_eq]
  rfl

theorem zero_splits : Splits (rankIdeal hg 0) (E hg) :=
  splits _ _ (zero_eq hg) (fun _ _ h => disjoint_elliptic (planes hg) h)

theorem zero_pair : rankIdeal hg 0 = E hg 0 ⊓ E hg 1 := by
  rw [zero_eq]
  refine le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1)) (le_iInf fun s => ?_)
  fin_cases s
  · exact inf_le_left
  · exact inf_le_right

def minors (g : Forms) (i : Fin 3 × Fin 3) : S :=
  pderiv (slot 0 i.1) (equation g) * pderiv (slot 1 i.2) (equation g)

include hg in
theorem minor_degree (i : Fin 3 × Fin 3) : (minors g i).IsHomogeneous 4 :=
  IsHomogeneous.mul (m := 2) (n := 2) (degree hg).pderiv (degree hg).pderiv

def singular := D hg ⊔ cut (minors g) (minor_degree hg)

include hg in
theorem minor_zero {R : Type} [CommRing R] [IsDomain R] (φ : S →+* R) :
    (∀ i, φ (minors g i) = 0) ↔
      OffBlock (coords φ) 0 ∨ OffBlock (coords φ) 1 := by
  have hh (s : Fin 2) : Critical (values φ (equation g)) s ↔ OffBlock (coords φ) s :=
    ⟨off_of_critical (planes hg) φ (center_zero φ) s,
      critical_of_off (planes hg) φ (center_zero φ) s⟩
  rw [← hh,← hh]
  constructor
  · intro h
    by_cases h₀ : Critical (values φ (equation g)) 0
    · exact .inl h₀
    · unfold Critical at h₀
      push Not at h₀
      obtain ⟨i,hi⟩ := h₀
      right
      intro j
      have hm := h (i,j)
      rw [minors,map_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hi
  · rintro (h|h) i
    · rw [minors,map_mul,show φ (pderiv (slot 0 i.1) (equation g)) = 0 from h i.1,zero_mul]
    · rw [minors,map_mul,show φ (pderiv (slot 1 i.2) (equation g)) = 0 from h i.2,mul_zero]

theorem singular_chart (a : Coord) (q : Ideal (S ⧸ ideal hg a)) [q.IsPrime] :
    ¬Algebra.IsSmoothAt ℂ q ↔ ∀ i, minors g i ∈ primeOver hg a q := by
  let P := primeOver hg a q
  let φ := Ideal.Quotient.mk P
  have he (x) : φ x = 0 ↔ x ∈ primeOver hg a q := Ideal.Quotient.eq_zero_iff_mem
  rw [smooth_iff]
  push Not
  rw [Fin.exists_fin_two,← (forall_congr' fun i => he (minors g i)),minor_zero hg φ]
  simp only [OffBlock,coords,he,slot]

theorem singular_support : (singular hg).support = (E hg 0).support ⊔ (E hg 1).support := by
  ext x
  let _ := x.isPrime
  rw [singular, Scheme.IdealSheafData.support_sup,divisor_join]
  change x ∈ (DegeneracySupport.join (planes hg) _).support ∧ x ∈ (cut _ _).support ↔
    x ∈ (elliptic (planes hg) 0).support ∨ x ∈ (elliptic (planes hg) 1).support
  rw [mem_join,mem_cut,minor_zero hg,elliptic,elliptic,mem_join,mem_join]
  have hu := center_zero (residue x)
  simp only [OnJoin,hu,true_and,Fin.forall_fin_two,Finset.mem_univ,
    Finset.mem_singleton,not_true_eq_false,false_implies,forall_const,zero_ne_one,
    one_ne_zero,not_false_eq_true,and_true]
  have hx (s) : OffBlock (coords (residue x)) s →
      radial (values (residue x) (equation g)) (coords (residue x)) s = 0 :=
    fun h => h.radial_zero _
  have h₀ := hx 0
  have h₁ := hx 1
  simp only [equation] at h₀ h₁
  tauto

theorem singular_reduction : (singular hg).radical = rankIdeal hg 0 := by
  have (s : Fin 2) : IsIntegral (E hg s).subscheme := curve_integral hg s
  rw [← vanishingIdeal_support,singular_support,vanishingIdeal_sup,zero_pair,
    ← eq_vanishingIdeal_of_isReduced_subscheme (E hg 0) _ rfl,
    ← eq_vanishingIdeal_of_isReduced_subscheme (E hg 1) _ rfl]

theorem zero_reduced : IsReduced (rankIdeal hg 0).subscheme := by
  rw [← singular_reduction,← vanishingIdeal_support]
  exact isReduced_subscheme_vanishingIdeal _

end NcCubic.Paper.Split
