/- Compatibility on schemes of the ambient and restricted
first-integral maps, via the two factorizations in Stacks 01MZ. -/
module
public import NcCubic.PaperFibresEmbedded
public import NcCubic.PaperZeroBlock
public import NcCubic.JoinProjective
public import StacksFrontier.AlgebraicGeometry.ProjMapComposition.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.RelativeProj (mapHomOfTop mapHomOfTop_eq_map)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk surjective_quotientMk)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option maxHeartbeats 480000

variable {k m : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}

def cubicIdeal (F : Poly (k+1) m) : Join.GrIdeal (BlockIndex (k+1) m) :=
  (Ideal.span {F}).homogeneousCore _

theorem cubicIdeal_eq (hF : F.IsHomogeneous 3) :
    (cubicIdeal F).toIdeal = Ideal.span {F} := by
  refine le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    ⟨3,hF⟩ (Ideal.mem_span_singleton_self _)

abbrev cubic (F : Poly (k+1) m) := Join.scheme (cubicIdeal F)

variable (hs : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)

def onCubic (F : Poly (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3) :
    grading k m →+*ᵍ quotientGrading (cubicIdeal F) :=
  (quotientMk (cubicIdeal F)).comp (gradedMap (truncated f) (weight_truncated hf))

include hs in
theorem factorization :
    (quotientMk (cubicIdeal F)).comp (gradedMap (system f) (weight_system hf)) =
      (onCubic F hf).comp (gradedRestriction k m) := by
  let Q := Ideal.Quotient.mkₐ ℂ (cubicIdeal F).toIdeal
  have hF : F.IsHomogeneous 3 := hs.symm ▸ PlaneGradient.total_homogeneous f hf
  have he : Q.comp (aeval (system f)) = (Q.comp (aeval (truncated f))).comp (restriction k m) := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨j,rfl⟩ := (lastBlock k m).surjective i
    rw [AlgHom.comp_apply,aeval_X,AlgHom.comp_apply,restriction,aeval_X,AlgHom.comp_apply]
    rcases j with j|⟨⟩
    · rw [truncated_eq,show lastBlock k m (.inl j) = omitLast k m j from rfl,input_old,aeval_X]
    · rw [lastBlock_last,input_last,equation,map_neg,map_sum,map_neg,eq_neg_iff_add_eq_zero,
        ← map_add,add_comm (system f (.inr (Fin.last k)))]
      have hz : Q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [cubicIdeal_eq hF]; exact Ideal.mem_span_singleton_self _)
      have hsum : (∑ x : Fin k, aeval (truncated f) (X (.inr x) : Coord k m)) +
          system f (.inr (Fin.last k)) = F := by
        rw [hs,Fin.sum_univ_castSucc]
        simp [truncated,system]
      rwa [hsum]
  exact GradedRingHom.ext fun g => DFunLike.congr_fun he g

def cubicDomain (F : Poly (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3) :
    (cubic F).Opens := mapDomain _ _ (onCubic F hf)

def cubicMap (F : Poly (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3) :
    (cubicDomain F hf).toScheme ⟶ scheme k m := mapHom _ _ (onCubic F hf)

def fromCubic (F : Poly (k+1) m) :=
  mapHom _ _ (quotientMk (cubicIdeal F))

theorem quotient_top (F : Poly (k+1) m) :
    mapDomain _ _ (quotientMk (cubicIdeal F)) = ⊤ :=
  mapDomain_eq_top_of_surjective _ _ _ (surjective_quotientMk _)

theorem base_top (k m : ℕ) : mapDomain _ _ (gradedRestriction k m) = ⊤ :=
  mapDomain_eq_top_of_surjective _ _ _ (onto k m)

theorem base_inclusion (k m : ℕ) :
    mapHomOfTop _ _ (gradedRestriction k m) (base_top k m) = inclusion k m :=
  mapHomOfTop_eq_map _ _ _ _ _

theorem cubic_inclusion (F : Poly (k+1) m) :
    mapHomOfTop _ _ (quotientMk (cubicIdeal F)) (quotient_top F) = Join.inclusion (cubicIdeal F) :=
  mapHomOfTop_eq_map _ _ _ _ _

include hs in
theorem square :
    ∃ e : (fromCubic F ⁻¹ᵁ domain (system f) (weight_system hf)).toScheme ≅
        (cubicMap F hf ⁻¹ᵁ mapDomain _ _ (gradedRestriction k m)).toScheme,
    e.hom ≫ (cubicMap F hf ∣_ mapDomain _ _ (gradedRestriction k m)) ≫
        mapHom _ _ (gradedRestriction k m) =
      (fromCubic F ∣_ domain (system f) (weight_system hf)) ≫
        integralMap (system f) (weight_system hf) :=
  ⟨_,factorizationIso_hom_comp _ _ _ _ _ _ _ _ (factorization hs hf)⟩

end NcCubic.Paper.Fibres.Weighted
