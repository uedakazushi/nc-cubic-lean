/- Inclusion of the join in the actual closed degeneracy subscheme. -/
module
public import NcCubic.JoinContainment

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial AlgebraicGeometry CategoryTheory BlockRank
open Degeneracy (space grading cut)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {F : Poly k m} {f : Potentials k m}

theorem cut_le {ι : Type} [Finite ι] {d : ℕ} (v : ι → Poly k m)
    (hv : ∀ t, (v t).IsHomogeneous d) (I : GrIdeal (BlockIndex k m))
    (h : ∀ t, v t ∈ I.toIdeal) : cut v hv ≤ (inclusion I).ker := by
  apply sup_eq_right.mp
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top Degeneracy.chart Degeneracy.cover
  intro a
  change (cut v hv).ideal (Degeneracy.chart a) ⊔ (inclusion I).ker.ideal (Degeneracy.chart a) = _
  rw [sup_eq_right, Degeneracy.cut_chart, Ideal.span_le, Set.range_subset_iff]
  intro t
  have ht : v t ∈ grading k m (d • 1) := by
    rw [show d • (1 : ℕ) = d by simp]
    exact hv t
  rw [Degeneracy.normalize, RingHom.comp_apply,
    Paper.DegreeOneChart.dehom_of_mem (grading k m) (s := X a)
      (isHomogeneous_X ℂ a) (n := d) (a := v t) (hv t)]
  exact ProjectiveSpectrum.Proj.chartFraction_mem_homogeneousIdealSheaf (grading k m)
    I (isHomogeneous_X ℂ a) Nat.one_pos d ⟨v t,ht⟩ (h t)

abbrev rankIdeal (hF : F.IsHomogeneous 3) (j : ℕ) : (space k m).IdealSheafData :=
  Degeneracy.cubicIdeal hF ⊔ Degeneracy.ambientIdeal hF (j+1)

variable {p : Fin k → Ternary} {S : Finset (Fin k)} {j : ℕ}

theorem rank_le (hF : F.IsHomogeneous 3) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) (hc : ∀ s, Curve (planes f s) (p s)) (hj : S.card = j+1) :
    rankIdeal hF j ≤ (inclusion (joinIdeal S m hc)).ker := by
  obtain ⟨ha,hb⟩ := sup_le_iff.mp (contained hf hsum hc hj)
  rw [Ideal.span_singleton_le_iff_mem] at ha
  refine sup_le (cut_le _ _ _ (fun _ => ha)) (cut_le _ _ _ (fun i => ?_))
  exact hb (Ideal.subset_span (Set.mem_range_self i))

theorem closed_lift {X Y : Scheme} (D : X.IdealSheafData) (g : Y ⟶ X)
    [IsClosedImmersion g] (h : D ≤ g.ker) :
    ∃ r : Y ⟶ D.subscheme, IsClosedImmersion r ∧ r ≫ D.subschemeι = g := by
  have he : D.subschemeι.ker ≤ g.ker := by rwa [D.ker_subschemeι]
  let r := IsClosedImmersion.lift D.subschemeι g he
  have hr : r ≫ D.subschemeι = g := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (r ≫ D.subschemeι) := hr.symm ▸ inferInstanceAs (IsClosedImmersion g)
  exact ⟨r, IsClosedImmersion.of_comp_isClosedImmersion r D.subschemeι, hr⟩

theorem join_in_rank (hF : F.IsHomogeneous 3) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) (hc : ∀ s, Curve (planes f s) (p s)) (hj : S.card = j+1) :
    IsIntegral (scheme (joinIdeal S m hc)) ∧
    topologicalKrullDim (scheme (joinIdeal S m hc)) = ↑(2*j+1) ∧
    (∃ r : scheme (joinIdeal S m hc) ⟶ (rankIdeal hF j).subscheme, IsClosedImmersion r ∧
      r ≫ (rankIdeal hF j).subschemeι = inclusion (joinIdeal S m hc)) ∧
    ↑(2*j+1) ≤ topologicalKrullDim (rankIdeal hF j).subscheme := by
  obtain ⟨hi,hd⟩ := projective_join S m hc hj
  obtain ⟨r,hr,he⟩ := closed_lift _ _ (rank_le hF hf hsum hc hj)
  exact ⟨hi,hd,⟨r,hr,he⟩,hd.ge.trans r.isClosedEmbedding.isInducing.topologicalKrullDim_le⟩

end NcCubic.Join
