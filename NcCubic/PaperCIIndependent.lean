/- A nonzero entry of a tangent bivector in a normalized chart
determines three independent coordinate forms modulo the conormal
space: the chart coordinate and the two coordinates of the entry. -/
module

public import NcCubic.PaperCIResidue

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module Matrix
variable {I σ : Type} [Fintype I] [Fintype σ] [DecidableEq σ]
    {p : ℕ} {G : I → σ → ℂ} {x : σ → ℂ} {b : σ → σ → ℂ}
    {a j k : σ}

omit [Fintype I] [DecidableEq σ] in
theorem Admissible.diag (h : Admissible G x b) (l : σ) : b l l = 0 := by
  have hz : (2:ℂ) * b l l = 0 := by
    rw [two_mul,add_eq_zero_iff_eq_neg]
    exact h.skew l l
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem three_independent (h : Admissible G x b) (ha : x a ≠ 0)
    (hb : ∀ l, b l a = 0) (hk : b j k ≠ 0) :
    LinearIndependent ℂ (Sum.elim G ![δ a,δ j,δ k]) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  have he (v : σ → ℂ) (hv : ∀ i, G i ⬝ᵥ v = 0) :
      c (.inr 0) * v a + c (.inr 1) * v j + c (.inr 2) * v k = 0 := by
    have hh := congrArg (fun u => u ⬝ᵥ v) hc
    simpa [sum_dotProduct,smul_dotProduct,Fintype.sum_sum_type,Fin.sum_univ_three,
      hv,δ] using hh
  have hk' : c (.inr 2) = 0 := by
    simpa [hb,h.diag,hk] using he (b j) (fun i => h.tangent i j)
  have hj' : c (.inr 1) = 0 := by
    simpa [hb,h.diag,h.skew j k,hk] using he (b k) (fun i => h.tangent i k)
  have ha' : c (.inr 0) = 0 := by simpa [hj',hk',ha] using he x h.radial
  rintro (i|l)
  · apply Fintype.linearIndependent_iff.mp h.independent (c ∘ Sum.inl) _ i
    simpa [Function.comp_def,Fintype.sum_sum_type,Fin.sum_univ_three,
      ha',hj',hk'] using hc
  · fin_cases l
    · exact ha'
    · exact hj'
    · exact hk'

theorem three_frame (D : Frame I σ p)
    (h : Admissible G x b) (ha : x a ≠ 0) (hb : ∀ l, b l a = 0) (hk : b j k ≠ 0) :
    ∃ B : Frame I σ p, (∀ i, B (.inl i) = G i) ∧
      ∀ l, B (.inr (.inl l)) = ![δ a,δ j,δ k] l := by
  obtain ⟨B,hB⟩ := extendRows _ (three_independent h ha hb hk) (J := Fin p) (by
    rw [Fintype.card_sum,add_assoc,← finrank_pi ℂ (ι := σ),finrank_eq_card_basis D]
    simp)
  refine ⟨B.reindex (Equiv.sumAssoc _ _ _),fun i => ?_,fun l => ?_⟩
  · rw [Basis.reindex_apply]
    exact hB (.inl i)
  · rw [Basis.reindex_apply]
    exact hB (.inr l)

end NcCubic.Paper.Adjunction
