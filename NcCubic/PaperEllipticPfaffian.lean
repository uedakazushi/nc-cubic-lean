/- The second exterior power cuts out the two cubic equations on
every affine chart, including on nonreduced test rings. -/
module

public import NcCubic.PaperEllipticForms

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry
open Degeneracy hiding equation partials
open DegeneracySupport
open CriticalCover (GrIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

def divisor : GrIdeal Coord := homogeneousSpan (term g) (term_degree hg)

abbrev D : (space 2 0).IdealSheafData := cut (term g) (term_degree hg)

abbrev E (s : Fin 2) := elliptic (planes hg) s

abbrev rankIdeal (j : ℕ) :=
  hypersurface (planes hg) ⊔ degeneration (planes hg) j

variable {R : Type} [CommRing R] (φ : S →+* R)

theorem center_zero : CenterZero (coords φ) := fun j => Fin.elim0 j

include hg in
theorem radial_term (s : Fin 2) :
    radial (values φ (equation g)) (coords φ) s = 3 * φ (term g s) := by
  rw [← plane_eq]
  exact radial_on_center_zero (planes hg) φ (center_zero φ) s

include hg in
theorem pfaffian_iff (a : Coord) (ha : coords φ a = 1) :
    φ (equation g) = 0 ∧ equations (equation g) 2 ≤ RingHom.ker φ ↔
      ∀ s, φ (term g s) = 0 := by
  rw [equations_le,conditions_succ _ _ 1]
  constructor
  · rintro ⟨hf,_,_,hr⟩
    rw [equation_eq,map_add] at hf
    have hx (s t : Fin 2) (hne : t ≠ s) (i : Fin 3) :
        (3 * φ (term g s)) * values φ (equation g) t i = 0 := by
      rw [← radial_term hg]
      exact (factors_one _ _ _).mp (hr s (Finset.mem_univ _)) t
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) i
    obtain ⟨w,hw⟩ := exists_normal φ (degree hg) (isolated hg) a ha
    have hz : 3 * φ (term g 0) = 0 := by
      rw [← mul_one (3 * φ _),← hw,differential_apply,Finset.mul_sum]
      apply Finset.sum_eq_zero
      rintro (⟨s,i⟩|j) _
      · rw [mul_left_comm]
        apply mul_eq_zero_of_right
        fin_cases s
        · rw [eq_neg_of_add_eq_zero_left hf,mul_neg,neg_mul,neg_eq_zero]
          exact hx 1 0 (by decide) i
        · exact hx 0 1 (by decide) i
      · exact Fin.elim0 j
    have h₀ : φ (term g 0) = 0 := by
      rw [← plane_eq, ← radial_iff (planes hg) φ (center_zero φ)]
      exact (radial_term hg φ 0).trans hz
    rw [h₀,zero_add] at hf
    intro s
    fin_cases s
    · exact h₀
    · exact hf
  · intro ht
    refine ⟨by rw [equation_eq,map_add,ht,ht,zero_add],fun j => Fin.elim0 j,?_,?_⟩
    · intro t i I hI hc
      have hm := (Finset.card_le_card hI).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ t))
      simp [hc] at hm
    · intro t _
      rw [radial_term hg,ht,mul_zero]
      exact factors_trivial _ _ _

theorem pfaffian : rankIdeal hg 1 = D hg := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro J
  rw [rankIdeal, Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,sup_le_iff,
    hypersurface,cubicIdeal,chart_cut,degeneration,ambientIdeal,cut_test,D,chart_cut]
  simp only [forall_const]
  exact pfaffian_iff hg (test a J) a (test_coord a J)

theorem divisor_join : D hg = DegeneracySupport.join (planes hg) Finset.univ := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro J
  rw [D,chart_cut,chart_join]
  let φ := test a J
  have he (s : Fin 2) := radial_iff (planes hg) φ (center_zero φ) s
  simp only [plane_eq] at he
  simp only [OnJoin,Finset.mem_univ,not_true_eq_false,false_implies,implies_true,
    true_and,forall_true_left]
  exact ⟨fun h => ⟨center_zero φ,fun s => (he s).mpr (h s)⟩,fun h s => (he s).mp (h.2 s)⟩

end NcCubic.Paper.Split
