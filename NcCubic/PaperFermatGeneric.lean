/- A single principal open on each reduced component suffices to
calculate the generic rank. Even its complex points are dense. -/
module
public import NcCubic.PaperFermatOpen

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open PrimeSpectrum
variable {N : ℕ} (hN : 5 ≤ N) (ρ : Partition N)

def bigCell :=
  locus hN ρ ∩ (basicOpen (fixedQuotient N (pivotProduct ρ)) : Set (PrimeSpectrum (Fixed N)))

theorem complex_big_iff (x : Fixed N →ₐ[ℂ] ℂ) :
    complexPoint x ∈ bigCell hN ρ ↔
      coneIdeal ρ ≤ RingHom.ker (ambient x).toRingHom ∧
      ∀ B, ambient x (u (pivot ρ B)) ≠ 0 := by
  rw [bigCell,Set.mem_inter_iff,complexPoint_in_locus,← pivotProduct_iff]
  exact Iff.rfl

theorem complex_big_chart (x : Fixed N →ₐ[ℂ] ℂ) (hx : complexPoint x ∈ bigCell hN ρ) :
    ∃ w, OpenWeights ρ w ∧ chart ρ w = ambient x := by
  obtain ⟨hc,hp⟩ := (complex_big_iff hN ρ x).mp hx
  exact ⟨inverseChart ρ (ambient x),hp,chart_inverse ρ _ hc hp⟩

def complexChart (w : ChartVar ρ → ℂ) := fromFrame hN ρ (chartFrame ρ w)

theorem ambient_chart (w : ChartVar ρ → ℂ) : ambient (complexChart hN ρ w) = chart ρ w :=
  ambient_frame hN ρ _

theorem chart_mem_bigCell (w : ChartVar ρ → ℂ) (hw : OpenWeights ρ w) :
    complexPoint (complexChart hN ρ w) ∈ bigCell hN ρ := by
  rw [complex_big_iff,ambient_chart]
  refine ⟨coneIdeal_le ρ _,fun B => ?_⟩
  rw [chart_pivot]
  exact hw B

theorem dense_complex :
    closure (complexPoint '' {x | complexPoint x ∈ bigCell hN ρ}) = locus hN ρ := by
  rw [← zeroLocus_vanishingIdeal_eq_closure,locus]
  suffices vanishingIdeal (complexPoint '' {x | complexPoint x ∈ bigCell hN ρ}) =
      component hN ρ by rw [this]
  ext z
  rw [mem_vanishingIdeal]
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    apply (component_mem hN ρ p).mpr
    refine dense_chart ρ _ (fun w hw => ?_)
    rw [← ambient_chart hN]
    exact h _ ⟨complexChart hN ρ w,chart_mem_bigCell hN ρ w hw,rfl⟩
  · rintro hp _ ⟨x,hx,rfl⟩
    exact hx.1 hp

theorem dense_bigCell : closure (bigCell hN ρ) = locus hN ρ := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.inter_subset_left
      (isClosed_of_mem_irreducibleComponents _ (locus_component hN ρ))
  · conv_lhs => rw [← dense_complex hN ρ]
    exact closure_mono (Set.image_preimage_subset _ _)

end NcCubic.Paper.Fermat
