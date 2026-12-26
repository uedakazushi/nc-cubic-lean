/- The prime ideal of the reduced join is the radical of the two
equations. Normality of their projective scheme then gives integrality. -/
module

public import NcCubic.PaperEllipticNormal

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory ResidualZero
open CriticalCover (embedding locus)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : FixedSmooth g)

theorem reduced_join :
    (divisor hg).toIdeal.radical = (Join.joinIdeal Finset.univ 0 (curves hg)).toIdeal := by
  change (Ideal.span (Set.range (term g))).radical =
    Join.cone (p := Join.equation Finset.univ 0 g) Finset.univ
  rw [Join.cone_eq,Finset.coe_univ,Set.image_univ]
  congr 2
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨.inl ⟨s,Finset.mem_univ _⟩,rfl⟩
  · rintro ⟨s|⟨s,i⟩|j,rfl⟩
    · exact ⟨s,rfl⟩
    · exact (Finset.mem_compl.mp s.property (Finset.mem_univ _)).elim
    · exact Fin.elim0 j

theorem integral : IsIntegral (locus (divisor hg)) := by
  let W := Join.joinIdeal Finset.univ 0 (curves hg)
  have hw : IsIntegral (locus W) := (Join.projective_join _ 0 (curves hg) (j := 1)
    (by simp)).1
  have he : Set.range (embedding (divisor hg)) = Set.range (embedding W) := by
    ext x
    rw [CriticalCover.mem_locus,CriticalCover.mem_locus]
    change _ ↔ (Join.joinIdeal _ _ (curves hg)).toIdeal ≤ _
    rw [← reduced_join hg]
    exact ⟨fun h => (Ideal.radical_mono h).trans x.isPrime.radical.le,
      fun h => Ideal.le_radical.trans h⟩
  let e := (embedding W).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr he.symm).trans
      (embedding (divisor hg)).isClosedEmbedding.isEmbedding.toHomeomorph.symm)
  have : IrreducibleSpace (locus (divisor hg)) := e.irreducibleSpace_iff.mp inferInstance
  have := normal hg
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem divisor_ker : (embedding (divisor hg)).ker = D hg := rfl

theorem closed_iso {X Y : Scheme} (j : Y ⟶ X) [IsClosedImmersion j]
    (I : X.IdealSheafData) (he : j.ker = I) : ∃ e : Y ≅ I.subscheme, e.hom ≫ I.subschemeι = j := by
  have hk : I.subschemeι.ker = j.ker := I.ker_subschemeι.trans he.symm
  have := IsClosedImmersion.isIso_lift _ _ hk
  exact ⟨asIso (IsClosedImmersion.lift I.subschemeι j hk.le),IsClosedImmersion.lift_fac _ _ _⟩

theorem integral_sheaf : IsIntegral (D hg).subscheme := by
  obtain ⟨e,_⟩ := closed_iso _ _ (divisor_ker hg)
  have := integral hg
  exact IsIntegral.of_isIso e.hom

end NcCubic.Paper.Split
