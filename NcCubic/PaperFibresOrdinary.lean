/- The orbit description for weight three agrees with closed
points of the ordinary projective scheme and with its degree-one
homogeneous vanishing ideals. -/
module
public import NcCubic.PaperFibresOrdinaryIso
public import NcCubic.PaperFibresBase

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory MvPolynomial Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable (k : ℕ)

def ordinaryClosedEquiv : Projectivization ℂ (Values k 0) ≃ closedPoints (ordinaryScheme k) :=
  (ordinaryEquiv k).symm.trans ((closedEquiv k 0).trans (ordinaryClosed k))

theorem ordinaryClosed_commutes (z : WeightedSpace k 0) :
    ordinaryClosedEquiv k (ordinaryEquiv k z) = ordinaryClosed k (closedEquiv k 0 z) := by
  rw [ordinaryClosedEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem ordinaryClosed_mk (x : Values k 0) (hx : x ≠ 0) :
    (ordinaryClosedEquiv k (Projectivization.mk ℂ x hx)).val = ordinaryTuple k x hx := by
  change (ordinaryClosedEquiv k (ordinaryEquiv k (point x hx))).val = _
  rw [ordinaryClosed_commutes]
  exact ordinaryClosed_point k x hx

/-- The isomorphism uses the canonical coefficient structures on
both schemes. Its action on every prime preserves the whole ideal. -/
structure OrdinaryPresentation : Prop where
  overBase : (ordinaryIso k).hom ≫ ordinaryToCoeff k = toCoeff k 0
  ideals : ∀ P : scheme k 0,
    ((ordinaryIso k).hom P).asHomogeneousIdeal.toIdeal = P.asHomogeneousIdeal.toIdeal
  tuples : ∀ (x : Values k 0) (hx : x ≠ 0),
    ((ordinaryIso k).hom (ofTuple x hx)).asHomogeneousIdeal =
      (RingHom.ker (eval x)).homogeneousCore (homogeneousSubmodule (Base k 0) ℂ)
  closed : ∀ (x : Values k 0) (hx : x ≠ 0),
    (ordinaryClosedEquiv k (Projectivization.mk ℂ x hx)).val = ordinaryTuple k x hx
  commutes : ∀ z : WeightedSpace k 0,
    ordinaryClosedEquiv k (ordinaryEquiv k z) = ordinaryClosed k (closedEquiv k 0 z)

theorem ordinary_presentation : OrdinaryPresentation k where
  overBase := ordinaryIso_over k
  ideals := ordinaryIso_ideal k
  tuples := ordinaryIso_tuple k
  closed := ordinaryClosed_mk k
  commutes := ordinaryClosed_commutes k

end NcCubic.Paper.Fibres.Weighted
