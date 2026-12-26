/- Differentiating the actual torus action on the scheme and proving
commutation on every open by restriction to the dense torus. -/
module
public import NcCubic.PaperToricData
public import NcCubic.PaperToricFlow
public import NcCubic.PaperToricCoordinates
public import NcCubic.PaperToricDense

@[expose] public noncomputable section
namespace NcCubic.Paper.Toric
open AlgebraicGeometry CategoryTheory Geometry VectorFields Infinitesimal
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Action
variable (A : Action f n)

def motion (i : Fin n) : Motion f where
  move {R} _ _ p := A.act (flow R i) (p.map (extend R))
  zero {R} _ _ p := by
    rw [A.natural,reduce_flow,A.one,Point.map_map,reduce_extend,Point.map_id]
  natural p e := by
    rw [A.natural,transport_flow,Point.map_map,Point.map_map,dualMap_comp]

def field (i : Fin n) : Fields f := (A.motion i).field

end Action

namespace Data
variable (T : Data f n)

theorem derivative_value (i j : Fin n) (p : Point f R) (h : p.In T.U.val) :
    p.value T.U.val h (VectorFields.act (T.field i) T.U.val (T.u j)) =
      if i = j then p.value T.U.val h (T.u j) else 0 := by
  refine ((T.motion i).value_field p T.U h (T.u j)).trans ?_
  refine (congrArg TrivSqZeroExt.snd
    (T.equivariant_value (flow R i) (p.map (extend R)) (h.map (extend R)) j)).trans ?_
  rw [Point.value_map _ _ _ h,flow_mul]

theorem derivative (i j : Fin n) :
    VectorFields.act (T.field i) T.U.val (T.u j) =
      if i = j then (T.u j : Γ(X,T.U.val)) else 0 := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  refine (Point.value_universal f T.U _).symm.trans ?_
  rw [T.derivative_value,Point.value_universal]

theorem commute_torus (i j : Fin n) (a : Γ(X,T.U.val)) :
    VectorFields.act (T.field i) T.U.val (VectorFields.act (T.field j) T.U.val a) =
      VectorFields.act (T.field j) T.U.val (VectorFields.act (T.field i) T.U.val a) := by
  let : Algebra ℂ Γ(X,T.U.val) := (AffineSmoothness.coefficientMap f T.U.val).toAlgebra
  let d (k : Fin n) := tangentSectionRelativeDerivation f T.U.val
    ((tangentSheaf f).val.map (homOfLE le_top).op (T.field k))
  have hd (k : Fin n) (b : Γ(X,T.U.val)) : d k b = VectorFields.act (T.field k) T.U.val b := rfl
  have hz (k : Fin n) : ⁅d i,d j⁆ (T.u k) = 0 := by
    rw [Derivation.commutator_apply,hd,hd,hd,hd,T.derivative,T.derivative]
    split_ifs <;> simp [T.derivative, *]
  have he := T.derivation_zero ⁅d i,d j⁆ hz a
  rw [Derivation.commutator_apply,hd,hd,hd,hd] at he
  exact sub_eq_zero.mp he

theorem commute [IsIntegral X] (i j : Fin n) (U : X.Opens) (a : Γ(X,U)) :
    VectorFields.act (T.field i) U (VectorFields.act (T.field j) U a) =
      VectorFields.act (T.field j) U (VectorFields.act (T.field i) U a) := by
  let : Nonempty T.U.val := T.nonempty
  exact commute_on_dense T.U _ _ (T.commute_torus i j) U a

theorem poisson [IsIntegral X] (i j : Fin n) :
    BivectorSatisfiesJacobi f (wedge (T.field i) (T.field j)) := by
  apply VectorFields.poisson
  intro U a b
  rw [T.commute i j U a,T.commute i j U b]
  simp

theorem independent [IsIntegral X] (i j : Fin n) (h : i ≠ j) :
    Independent (T.field i) (T.field j) := by
  let : Nonempty T.U.val := T.nonempty
  refine ⟨T.U.val,T.u i,T.u j,?_⟩
  simp only [det,T.derivative,ite_eq_right h,ite_eq_right (Ne.symm h),zero_mul,sub_zero]
  exact mul_ne_zero (T.u i).ne_zero (T.u j).ne_zero

end Data
end NcCubic.Paper.Toric
