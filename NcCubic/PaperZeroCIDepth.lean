/- A positive-dimensional projective complete intersection has local
cone of depth at least two at the vertex. -/
module

public import NcCubic.PaperZeroCILocalCone

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Cone
open MvPolynomial AlgebraicGeometry CriticalCover
open IsLocalRing (maximalIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} [Fintype σ] {I : GrIdeal σ} {ds : List ℕ}

theorem poly_cm (p : Ideal (S σ)) [p.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have hk : ∀ (p : Ideal ℂ) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
    fun _ _ => isMaximalCohenMacaulay_self_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  exact Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial hk p _

theorem regular_origin (rs : List (S σ)) (hr : RingTheory.Sequence.IsRegular (S σ) rs)
    (ho : Ideal.ofList rs ≤ origin σ) :
    RingTheory.Sequence.IsRegular (T σ) (rs.map (loc σ)) := by
  have hd : ringKrullDim (S σ) = (Fintype.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Semifield.toIsField ℂ), zero_add, Nat.card_eq_fintype_card]
  have hp : Ideal.ofList rs ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) ho
  exact (Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular
    (k := ℂ) poly_cm (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) _ hd rs hp
      ((dim_le rs hr.toIsWeaklyRegular).trans hd.le)).2 _ ho (T σ)

theorem dim_T : ringKrullDim (T σ) = (Fintype.card σ : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (origin σ) (T σ),
    Stacks.MvPolynomial.height_eq_natCard_of_isMaximal ℂ σ (origin σ),
    Nat.card_eq_fintype_card]
  simp

theorem local_depth (hc : CompleteIntersection I ds) (hd : ds.length + 2 ≤ Fintype.card σ) :
    ∃ _ : IsLocalRing (ring I), (2 : ℕ∞) ≤ Module.depth (ring I) (maximalIdeal (ring I)) (ring I) := by
  obtain ⟨fs,rfl,_,he,hr⟩ := hc
  let rs := fs.map Prod.fst
  have hp := hr.top_ne_smul
  rw [smul_eq_mul,Ideal.mul_top,he] at hp
  have ho : Ideal.ofList rs ≤ origin σ := he.le.trans (le_origin I (Ne.symm hp))
  let xs := rs.map (loc σ)
  have hx : ∀ x ∈ xs, x ∈ maximalIdeal (T σ) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (origin σ)]
    exact Ideal.mem_map_of_mem _ (ho (Ideal.subset_span ha))
  have hci := (Stacks.CohenMacaulay.RegularSequence.solution
    (poly_cm (origin σ)) xs hx).2 (regular_origin rs hr ho)
  have H := hci.2 xs.length le_rfl
  have heq : Ideal.ofList xs = ideal I := by
    rw [ideal,← he, Ideal.map_ofList]
  rw [List.take_length, heq] at H
  obtain ⟨hl,hcm,hdi⟩ := H
  unfold Module.IsMaximalCohenMacaulay at hcm
  refine ⟨hl,?_⟩
  rw [← hcm,dim_T] at hdi
  obtain ⟨d,hℓ⟩ := Nat.exists_eq_add_of_le (show xs.length + 2 ≤ Fintype.card σ from by
    simpa [xs,rs] using hd)
  rw [hℓ,show xs.length + 2 + d = 2 + d + xs.length by omega] at hdi
  have he := Join.eq_nat_of_add_eq hdi
  have he' : Module.depth (ring I) (maximalIdeal (ring I)) (ring I) = (↑(2+d) : ℕ∞) := by
    exact WithBot.coe_injective he
  rw [he']
  exact_mod_cast Nat.le_add_right 2 d

end NcCubic.Paper.ResidualZero.Cone
