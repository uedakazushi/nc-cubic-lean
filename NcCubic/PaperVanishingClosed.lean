/- Closed points detect functions on the normalized charts.
The proof uses affine reducedness and the Nullstellensatz. -/
module

public import NcCubic.PaperVanishingChartJet

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial ResidualZero
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} {Z : Variety r n} (x : Z.Point) (a : Idx r)

theorem normal_id (h : x.coord a = 1) (ha : x.coord a ≠ 0) :
    (normal x a ha).coord = x.coord := by
  change (x.coord a)⁻¹ • x.coord = _
  rw [h,inv_one,one_smul]

theorem cEv_id (h : x.coord a = 1) (ha : x.coord a ≠ 0) (f : S r) :
    cEv x a ha (Z.sectionsMap a f) = eval x.coord f := by
  rw [cEv_map,normal_id x a h ha]

theorem cEv_detect (f : Z.R a) (h : ∀ (x : Z.Point) (ha : x.coord a ≠ 0),
    x.coord a = 1 → cEv x a ha f = 0) : f = 0 := by
  obtain ⟨g,rfl⟩ := Z.sections_surjective a f
  change Z.normEquiv a (Ideal.Quotient.mk (slice Z.ideal a) g) = 0
  rw [EmbeddingLike.map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  apply (Ideal.isRadical_iff_quotient_reduced _).mpr (Z.chart_reduced a)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
  intro y hy
  have he : y a = 1 := by
    have h0 := hy (X a - 1) (show X a - 1 ∈ slice Z.ideal a from
      Ideal.mem_sup_right (Ideal.subset_span rfl))
    rwa [aeval_eq_eval,map_sub,eval_X,map_one,sub_eq_zero] at h0
  have hne : y ≠ 0 := by
    intro hz
    simp [hz] at he
  have hf (i : Z.Index) : eval y (Z.F i) = 0 :=
    hy _ (Ideal.mem_sup_left (by
      rw [← Z.presentation.ideal]
      exact Ideal.subset_span (Set.mem_range_self i)))
  let z : Z.Point := ⟨y,hne,hf⟩
  have hz : z.coord a ≠ 0 := ne_zero_of_eq_one he
  exact (cEv_id z a he hz g).symm.trans (h z hz he)

end NcCubic.Paper.LowTwist.Variety
