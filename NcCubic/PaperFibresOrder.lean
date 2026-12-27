/- The specialization order of a weighted Proj. -/
module
public import NcCubic.PaperFibresClosed
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry TopologicalSpace MvPolynomial Log Order
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {k m : ℕ}
abbrev Points (k m : ℕ) := ProjectiveSpectrum (grading k m)

instance quasiSober : QuasiSober (Points k m) :=
  inferInstanceAs (QuasiSober (scheme k m))

def closureOf (x : Points k m) : IrreducibleCloseds (Points k m) :=
  ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩

theorem closure_le {x y : Points k m} : closureOf x ≤ closureOf y ↔ y ≤ x := by
  rw [ProjectiveSpectrum.le_iff_mem_closure]
  change closure {x} ⊆ closure {y} ↔ _
  rw [isClosed_closure.closure_subset_iff,Set.singleton_subset_iff]

def pointOrder (k m : ℕ) : (Points k m)ᵒᵈ ≃o IrreducibleCloseds (Points k m) where
  toFun x := closureOf (OrderDual.ofDual x)
  invFun Y := OrderDual.toDual Y.isIrreducible.genericPoint
  left_inv x := by
    let X := closureOf (OrderDual.ofDual x)
    have h : closureOf (X.isIrreducible.genericPoint) = X :=
      SetLike.ext' (X.isIrreducible.closure_genericPoint X.isClosed)
    exact congrArg OrderDual.toDual
      (le_antisymm (closure_le.mp h.ge) (closure_le.mp h.le))
  right_inv Y := SetLike.ext' (Y.isIrreducible.closure_genericPoint Y.isClosed)
  map_rel_iff' := closure_le

theorem topological_eq (k m : ℕ) :
    topologicalKrullDim (scheme k m) = krullDim (Points k m) := by
  change krullDim (IrreducibleCloseds (Points k m)) = _
  rw [← krullDim_eq_of_orderIso (pointOrder k m),krullDim_orderDual]

abbrev Cone (k m : ℕ) := PrimeSpectrum (MvPolynomial (Base k m) ℂ)
def vertex (k m : ℕ) : Cone k m := ⟨RingHom.ker (eval 0),RingHom.ker_isPrime _⟩
def conePrime (x : Points k m) : Cone k m := ⟨x.asHomogeneousIdeal.toIdeal,x.isPrime⟩

theorem below_vertex (x : Points k m) : conePrime x < vertex k m := by
  refine lt_of_le_not_ge ?_ ?_
  · intro g hg
    change g ∈ x.asHomogeneousIdeal.toIdeal at hg
    change eval (0 : Values k m) g = 0
    rw [eval_zero]
    change g.coeff 0 = 0
    have he := weightedHomogeneousComponent_mem_of_mem ℂ weight x.asHomogeneousIdeal.isHomogeneous hg 0
    rw [weightedHomogeneousComponent_zero g (fun i => (weight_pos i).ne')] at he
    by_contra hn
    exact x.isPrime.ne_top
      (x.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem he ((isUnit_iff_ne_zero.mpr hn).map C))
  · intro h
    apply x.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro d hd g hg
    exact h (show g ∈ (vertex k m).asIdeal from
      (show eval 0 g = 0 from zero_value hd (show g ∈ grading k m d from hg)))

theorem conePrime_strict (k m : ℕ) :
    StrictMono (WithTop.recTopCoe (C := fun _ : WithTop (Points k m) => Cone k m)
      (vertex k m) conePrime) := by
  rw [WithTop.strictMono_iff]
  exact ⟨fun _ _ h => h,below_vertex⟩

end NcCubic.Paper.Fibres.Weighted
