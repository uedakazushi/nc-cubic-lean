/- In the absence of weight-one coordinates the weighted Proj is
ordinary projective space over the same Spec ℂ. On tuples the
isomorphism simply keeps the homogeneous vanishing ideal. -/
module
public import NcCubic.PaperFibresOrdinaryOver
public import NcCubic.PaperFibresOrdinaryCoeff

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

def ordinaryIso : scheme k 0 ≅ ordinaryScheme k := (divide k).iso (triple k)

theorem ordinaryIso_over : (ordinaryIso k).hom ≫ ordinaryToCoeff k = toCoeff k 0 :=
  (divide k).compatible (triple k) (constants k 0) (ordinaryConstants k) (fun _ => rfl)

def ordinaryOver : Over.mk (toCoeff k 0) ≅ Over.mk (ordinaryToCoeff k) :=
  Over.isoMk (ordinaryIso k) (ordinaryIso_over k)

theorem ordinaryIso_ideal (P : scheme k 0) :
    ((ordinaryIso k).hom P).asHomogeneousIdeal.toIdeal = P.asHomogeneousIdeal.toIdeal := rfl

theorem ordinaryIso_tuple (x : Values k 0) (hx : x ≠ 0) :
    ((ordinaryIso k).hom (ofTuple x hx)).asHomogeneousIdeal =
      (RingHom.ker (eval x)).homogeneousCore (ordinaryGrading k) :=
  HomogeneousIdeal.ext (homogeneousCore_eq k (RingHom.ker (eval x)))

def ordinaryTuple (x : Values k 0) (hx : x ≠ 0) : ProjectiveSpectrum (ordinaryGrading k) where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (ordinaryGrading k)
  isPrime := (RingHom.ker_isPrime (eval x)).homogeneousCore
  not_irrelevant_le := by
    rw [← ordinaryIso_tuple k x hx]
    exact ((ordinaryIso k).hom (ofTuple x hx)).not_irrelevant_le

theorem ordinaryIso_ofTuple (x : Values k 0) (hx : x ≠ 0) :
    (ordinaryIso k).hom (ofTuple x hx) = ordinaryTuple k x hx :=
  ProjectiveSpectrum.ext (ordinaryIso_tuple k x hx)

def ordinaryClosed : closedPoints (scheme k 0) ≃ closedPoints (ordinaryScheme k) :=
  let e := Scheme.homeoOfIso (ordinaryIso k)
  e.toEquiv.subtypeEquiv fun p => by
    change p ∈ closedPoints (scheme k 0) ↔
      p ∈ e ⁻¹' closedPoints (ordinaryScheme k)
    rw [e.isClosedEmbedding.preimage_closedPoints]

theorem ordinaryClosed_point (x : Values k 0) (hx : x ≠ 0) :
    (ordinaryClosed k (closedEquiv k 0 (point x hx))).val = ordinaryTuple k x hx :=
  ordinaryIso_ofTuple k x hx

end NcCubic.Paper.Fibres.Weighted
