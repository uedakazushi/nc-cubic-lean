/- Regrading commutes with the closed embeddings of the two
first-integral bases. We use reducedness of ordinary projective
space and the criterion for equality of morphisms over ℂ. -/
module
public import NcCubic.PaperFibresOrdinaryProper
public import NcCubic.PaperFibresOrdinaryHyperplane
public import NcCubic.PaperFibresOver

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

theorem ordinary_conjugate :
    ordinaryInclusion k =
      (ordinaryIso k).inv ≫ inclusion k 0 ≫ (ordinaryIso (k+1)).hom := by
  have := ordinaryProper (k+1)
  have := ordinaryReduced k
  refine ext_of_apply_eq (ordinaryToCoeff (k+1)) Set.univ isOpen_univ.isLocallyClosed
    dense_univ (fun _ _ _ => rfl) ?_
  rw [ordinary_over,Category.assoc,Category.assoc,ordinaryIso_over,inclusion_over,
    ← ordinaryIso_over,
    Iso.inv_hom_id_assoc]

theorem ordinary_square :
    (ordinaryIso k).hom ≫ ordinaryInclusion k =
      inclusion k 0 ≫ (ordinaryIso (k+1)).hom := by
  rw [ordinary_conjugate,Iso.hom_inv_id_assoc]

theorem ordinary_inclusion_tuple (x : Values k 0) (hx : x ≠ 0) :
    ordinaryInclusion k (ordinaryTuple k x hx) =
      ordinaryTuple (k+1) (complete x) (complete_ne_zero hx) := by
  rw [← ordinaryIso_ofTuple,← Scheme.Hom.comp_apply,ordinary_square,Scheme.Hom.comp_apply,
    inclusion_apply,ordinaryIso_ofTuple]

end NcCubic.Paper.Fibres.Weighted
