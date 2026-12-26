/- The component orbit of an unordered partition is read from its
support. Nonvanishing of a mixed coordinate detects exactly when a
given pair of distinct indices lie in the same part. -/
module
public import NcCubic.PaperFermatStackPull
public import NcCubic.PaperFermatStackShape
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
variable {N : ℕ} (hN : 5 ≤ N)

theorem pair (ρ : Partition N) (i j : Fin N) :
    owner ρ i = owner ρ j ↔ i = j ∨ ∃ k, u ![i,j,k] ∉ coneIdeal ρ := by
  constructor
  · intro he
    by_cases hij : i = j
    · exact Or.inl hij
    obtain ⟨k,hk,hki,hkj⟩ := third ρ (B := owner ρ j) (i := i) (j := j)
    refine Or.inr ⟨k,u_not_mem ρ (B := owner ρ j) ?_ ?_⟩
    · intro a
      fin_cases a <;> simp [he,hk]
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> grind
  · rintro (rfl | ⟨k,hk⟩)
    · rfl
    by_contra hn
    apply hk
    apply u_mem
    rintro ⟨B,hB⟩
    exact hn ((hB 0).trans (hB 1).symm)

abbrev moveComponents :=
  ComponentOrbit.orbit (homeomorphs (show 0 < N by omega))

theorem transports (z : Diagonal N) (σ : Perm N) {ρ τ : Partition N}
    (h : homeomorphs (show 0 < N by omega) (normalized z σ) '' locus hN ρ = locus hN τ)
    (i j : Fin N) : owner ρ i = owner ρ j ↔ owner τ (σ i) = owner τ (σ j) := by
  have he (k : Fin N) :
      u ![σ i,σ j,σ k] ∈ coneIdeal τ ↔ u ![i,j,k] ∈ coneIdeal ρ := by
    have ht : ![σ i,σ j,σ k] = σ ∘ ![i,j,k] := by funext a; fin_cases a <;> rfl
    rw [ht,← pull_locus hN _ h,pull_mem (by omega)]
  rw [pair,pair,Equiv.apply_eq_iff_eq]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨k,hk⟩
    exact ⟨σ k,mt (he k).mp hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨a,rfl⟩ := σ.surjective k
    exact ⟨a,mt (he a).mpr hk⟩

theorem image_iff (z : Diagonal N) (σ : Perm N) (ρ τ : Partition N) :
    homeomorphs (show 0 < N by omega) (normalized z σ) '' locus hN ρ = locus hN τ ↔
      ∀ i j, owner ρ i = owner ρ j ↔ owner τ (σ i) = owner τ (σ j) := by
  refine ⟨fun h => transports hN z σ h,?_⟩
  intro h
  let p := normalized z σ
  have hc := ComponentOrbit.translate (homeomorphs (show 0 < N by omega))
    (componentEquiv hN ρ) p
  obtain ⟨η,hη⟩ := (componentEquiv hN).surjective ⟨_,hc⟩
  have he : homeomorphs (show 0 < N by omega) p '' locus hN ρ = locus hN η :=
    (congrArg Subtype.val hη).symm
  have he' : η = τ := by
    apply partition_ext
    intro i j
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨b,rfl⟩ := σ.surjective j
    exact (transports hN z σ he a b).symm.trans (h a b)
  exact he.trans (congrArg (locus hN) he')

theorem orbit_iff (ρ τ : Partition N) :
    (moveComponents hN).r (componentEquiv hN ρ) (componentEquiv hN τ) ↔
      shape ρ = shape τ := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨z,σ,rfl⟩ := decomposition (by omega) p
    exact shape_of_perm ρ τ σ (transports hN z σ hp)
  · intro he
    obtain ⟨σ,hσ⟩ := perm_of_shape ρ τ he
    exact ⟨normalized 1 σ,(image_iff hN 1 σ ρ τ).mpr hσ⟩

def quotientShape : Quotient (moveComponents hN) ≃ Shapes N := by
  let f : irreducibleComponents (PrimeSpectrum (Fixed N)) → Shapes N :=
    fun C => shape ((componentEquiv hN).symm C)
  have he (C D : irreducibleComponents (PrimeSpectrum (Fixed N))) :
      (moveComponents hN).r C D ↔ f C = f D := by
    simpa only [f,Equiv.apply_symm_apply] using
      orbit_iff hN ((componentEquiv hN).symm C) ((componentEquiv hN).symm D)
  refine Equiv.ofBijective (Quotient.lift f (fun C D => (he C D).mp)) ⟨?_,?_⟩
  · intro C D
    induction C using Quotient.inductionOn with | _ C =>
    induction D using Quotient.inductionOn with | _ D =>
    exact fun h => Quotient.sound ((he C D).mpr h)
  · intro p
    obtain ⟨ρ,rfl⟩ := shape_surjective N p
    exact ⟨⟦componentEquiv hN ρ⟧,congrArg shape ((componentEquiv hN).symm_apply_apply ρ)⟩

end NcCubic.Paper.Fermat.Symmetry
