/- A-v66, last sentence of the comparison of component counts.
Over a dense principal open the fixed Poisson scheme has the
Plücker cone as its reduction. In particular the entire fixed
scheme and its quotient stack are irreducible. -/
module
public import NcCubic.GenericFixed
public import NcCubic.GenericOpen
public import NcCubic.PaperFixedPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open AlgebraicGeometry MvPolynomial JacobiEquations Family
open StackQuotient ProjectiveAut
attribute [local instance] Family.coeffFintype Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

section
variable {N : ℕ} (hN : 5 ≤ N) {F : CubicPolynomial N} (hn : F ≠ 0)
    (hd : F.IsHomogeneous 3) (hs : HasIsolatedGradientZero F)

include hN hn hd hs in
theorem jacobi_at {x : Variables N → ℂ} (hx : tensorAt x ≠ 0) :
    universalIdeal F ≤ RingHom.ker (aeval x).toRingHom ↔
      HasBlockNormalForm F (exteriorTrivectorEquiv N (tensorAt x)) := by
  have he := universalIdeal_complex_iff F (tensorAt x)
  unfold tensorAt at *
  rw [Equiv.symm_apply_apply] at he
  exact he.trans (theorem113_affine N hN F _ hn hd hs
    ((map_ne_zero_iff _ (exteriorTrivectorEquiv N).injective).mpr hx))

include hN hn hd hs in
theorem affine_cone (hk : ∀ D : BlockData F, D.k = 1) :
    (universalIdeal F).radical = kernel N := by
  apply le_antisymm
  · have hp : (kernel N).IsPrime := inferInstance
    rw [← hp.radical]
    apply Ideal.radical_mono
    intro p h
    apply dense_frames (by omega) p
    intro x he hx
    obtain ⟨v,hv⟩ := (field_points (aeval x)).mp he
    obtain ⟨D,_,hD⟩ := one_block hd (by omega) v (hv ▸ hx)
    have hd' : tensorAt x = D.volume := hv.trans hD.symm
    exact ((jacobi_at hN hn hd hs hx).mpr (hd'.symm ▸ D.form)) h
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro p hp
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  suffices kernel N ≤ RingHom.ker (aeval x).toRingHom from this hp
  apply (field_points _).mpr
  by_cases ht : tensorAt x = 0
  · exact ⟨0,ht.trans ((exteriorPower.ιMulti ℂ 3).map_coord_zero 0 rfl).symm⟩
  obtain ⟨D,hD⟩ := BlockData.of_form ((jacobi_at hN hn hd hs ht).mp hx)
  have he : tensorAt x = D.volume := (exteriorTrivectorEquiv N).injective hD
  let s : Fin D.k := ⟨0,D.positive⟩
  refine ⟨fun j => D.basis (.inl (s,j)),he.trans ?_⟩
  rw [BlockData.volume,Finset.sum_eq_single s]
  · intro t _ h
    exact (h (Fin.ext (by have := hk D; omega))).elim
  · simp

theorem quotient_irreducible {R : Type} [CommRing R] (I : Ideal R) (h : I.radical.IsPrime) :
    IrreducibleSpace (PrimeSpectrum (R ⧸ I)) := by
  have he := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  apply he.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
  apply Subtype.irreducibleSpace
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker,PrimeSpectrum.isIrreducible_zeroLocus_iff]
  exact h

end

theorem fixed_irreducible (n : ℕ) (hn : 3 ≤ n) :
    CubicLocus.Generically 0 (fun c : Coeff (n+2) → ℂ =>
      ∃ F : Equation (n+2) ℂ, F.form = ofCoeffs c ∧
        (universalIdeal F.form).radical = kernel (n+2) ∧
        IrreducibleSpace (Poisson F).left ∧
        (∃ C : BigFppfSite.{0}, Suitable C (presentation F (Nat.succ_pos (n+1)))) ∧
        ∀ (C : BigFppfSite.{0}) (H : Suitable C (presentation F (Nat.succ_pos (n+1)))),
          IrreducibleSpace H.points) := by
  apply (general (show 0 < n+2 by omega)).mono
  rintro c _ _ ⟨he,hg,hk⟩
  let F : Equation (n+2) ℂ :=
    ⟨ofCoeffs c,ofCoeffs_homogeneous c,(smooth_iff_isolated _).mpr hg⟩
  have h : (universalIdeal F.form).radical = kernel (n+2) :=
    affine_cone (by omega) he F.homogeneous hg hk
  have hi : IrreducibleSpace (Poisson F).left :=
    quotient_irreducible (universalIdeal F.form) (by rw [h]; infer_instance)
  refine ⟨F,rfl,h,hi,exists_site _,?_⟩
  intro C H
  have ht := stackChart F H
  have : IrreducibleSpace (presentation F (Nat.succ_pos (n+1))).objects.left := hi
  exact ht.onto.irreducibleSpace ht.continuous

end NcCubic.Paper.Generic
