/- The ordinary projective bases and the hyperplane cut out
by the sum of the cubic values, together with the dominant
rational map on X and its maximal-rank fibres. -/
module
public import NcCubic.PaperFibresOrdinarySquare
public import NcCubic.PaperFibresOrdinaryProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

theorem ordinary_range_tuple (x : Values (k+1) 0) (hx : x ≠ 0) :
    ordinaryTuple (k+1) x hx ∈ Set.range (ordinaryInclusion k) ↔ sumActive x = 0 := by
  rw [ordinary_range,← ordinaryIso_ofTuple]
  change equation (k+1) 0 ∈ (ofTuple x hx).asHomogeneousIdeal ↔ _
  rw [mem_tuple (equation_degree (k+1) 0),equation,map_sum]
  simp only [eval_X,sumActive]

structure OrdinaryBases : Prop where
  ambient : OrdinaryPresentation (k+1)
  restricted : OrdinaryPresentation k
  proper : IsProper (ordinaryToCoeff (k+1)) ∧ IsProper (ordinaryToCoeff k)
  reduced : AlgebraicGeometry.IsReduced (ordinaryScheme (k+1)) ∧
    AlgebraicGeometry.IsReduced (ordinaryScheme k)
  closed : IsClosedImmersion (ordinaryInclusion k)
  overBase : ordinaryInclusion k ≫ ordinaryToCoeff (k+1) = ordinaryToCoeff k
  square : (ordinaryIso k).hom ≫ ordinaryInclusion k =
    inclusion k 0 ≫ (ordinaryIso (k+1)).hom
  linear : (equation (k+1) 0).IsHomogeneous 1
  kernel : RingHom.ker (ordinaryRestriction k) = Ideal.span {equation (k+1) 0}
  image : ∀ p : ordinaryScheme (k+1),
    p ∈ Set.range (ordinaryInclusion k) ↔ equation (k+1) 0 ∈ p.asHomogeneousIdeal
  tuple : ∀ (x : Values k 0) (hx : x ≠ 0), ordinaryInclusion k (ordinaryTuple k x hx) =
    ordinaryTuple (k+1) (complete x) (complete_ne_zero hx)
  range : ∀ (x : Values (k+1) 0) (hx : x ≠ 0),
    ordinaryTuple (k+1) x hx ∈ Set.range (ordinaryInclusion k) ↔ sumActive x = 0

theorem ordinary_bases : OrdinaryBases k where
  ambient := ordinary_presentation (k+1)
  restricted := ordinary_presentation k
  proper := ⟨ordinaryProper (k+1),ordinaryProper k⟩
  reduced := ⟨ordinaryReduced (k+1),ordinaryReduced k⟩
  closed := ordinary_closed k
  overBase := ordinary_over k
  square := ordinary_square k
  linear := ordinary_linear k
  kernel := ordinary_kernel k
  image := ordinary_range k
  tuple := ordinary_inclusion_tuple k
  range := ordinary_range_tuple k

end NcCubic.Paper.Fibres.Weighted
