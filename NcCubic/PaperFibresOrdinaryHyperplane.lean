/- The target for the cubic embeds as the ordinary hyperplane
whose linear equation is the sum of all active coordinates. Both
the grading comparison and this embedding are over Spec ℂ. -/
module
public import NcCubic.PaperFibresOrdinary
public import NcCubic.PaperFibresEmbedded
public import NcCubic.PaperFibresOrdinaryScalar
public import NcCubic.PaperFibresOrdinaryImage

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

theorem ordinary_linear : (equation (k+1) 0).IsHomogeneous 1 :=
  (divide (k+1)).mem (equation_degree (k+1) 0)

theorem ordinary_degree {i : ℕ} {x : Coord (k+1) 0}
    (hx : x ∈ ordinaryGrading (k+1) i) :
    gradedRestriction k 0 x ∈ ordinaryGrading k i := by
  have he : (divide k).degree ((triple (k+1)).degree i) = i := by
    change (3*i + 2)/3 = i
    omega
  exact he ▸ (divide k).mem ((gradedRestriction k 0).map_mem ((triple (k+1)).mem hx))

def ordinaryRestriction : ordinaryGrading (k+1) →+*ᵍ ordinaryGrading k :=
  ⟨(gradedRestriction k 0).toRingHom,ordinary_degree k⟩

theorem ordinary_onto : Function.Surjective (ordinaryRestriction k) := onto k 0

theorem ordinary_kernel :
    RingHom.ker (ordinaryRestriction k) = Ideal.span {equation (k+1) 0} :=
  restriction_ker k 0

def ordinaryInclusion : ordinaryScheme k ⟶ ordinaryScheme (k+1) :=
  Proj.map (ordinaryRestriction k) (Proj.irrelevant_le_map_of_surjective _ (ordinary_onto k))

instance ordinary_closed : IsClosedImmersion (ordinaryInclusion k) :=
  Proj.isClosedImmersion_map_of_surjective' _ (ordinary_onto k)

theorem ordinary_over :
    ordinaryInclusion k ≫ ordinaryToCoeff (k+1) = ordinaryToCoeff k :=
  Reindex.map_over (ordinaryRestriction k) _ (ordinaryConstants (k+1)) (ordinaryConstants k)
    (fun r => aeval_C (inputs k 0) r)

theorem ordinary_range (p : ordinaryScheme (k+1)) :
    p ∈ Set.range (ordinaryInclusion k) ↔ equation (k+1) 0 ∈ p.asHomogeneousIdeal := by
  rw [ordinaryInclusion,Reindex.mem_range_iff _ _ (ordinary_onto k),ordinary_kernel,
    Ideal.span_singleton_le_iff_mem]
  rfl

end NcCubic.Paper.Fibres.Weighted
