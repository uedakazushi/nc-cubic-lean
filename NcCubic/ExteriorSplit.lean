/- Separating the four possible degrees in a single ternary block. -/
module
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open Module ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev Ext (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] := ExteriorAlgebra R M

def contract (d : Dual R M) : Ext R M →ₗ[R] Ext R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d

theorem contract_mul (d : Dual R M) (v : M) (x : Ext R M) :
    contract d (ι R v * x) = d v • x - ι R v * contract d x :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

@[simp] theorem contract_one (d : Dual R M) : contract d 1 = 0 := by
  rw [← map_one (algebraMap R (Ext R M))]
  exact CliffordAlgebra.contractLeft_algebraMap _ _ _

theorem anti (v w : M) : ι R v * ι R w = -(ι R w * ι R v) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)

theorem anti_tail (v w : M) (x : Ext R M) :
    ι R v * (ι R w * x) = -(ι R w * (ι R v * x)) := by
  rw [← mul_assoc, anti v w, neg_mul, mul_assoc]

theorem double (v : M) (x : Ext R M) : ι R v * (ι R v * x) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

/-- Splitting off a single direction does not use division, a rank
assumption or reducedness of the coefficient ring. -/
theorem split_direction (d : Dual R M) (v : M) (hv : d v = 1)
    (x y : Ext R M) (hx : contract d x = 0) (hy : contract d y = 0) :
    x + ι R v * y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hh := congrArg (contract d) h
    rw [map_add, hx, contract_mul, hv, one_smul, hy, mul_zero, sub_zero, zero_add, map_zero] at hh
    exact ⟨by simpa only [hh, mul_zero, add_zero] using h,hh⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Bivector with the cyclic signs in the Jacobian bracket. -/
def biv (v : Fin 3 → M) (a : Fin 3 → R) : Ext R M :=
  a 0 • (ι R (v 1) * ι R (v 2)) + a 1 • (ι R (v 2) * ι R (v 0)) +
    a 2 • (ι R (v 0) * ι R (v 1))

def vol (v : Fin 3 → M) : Ext R M := ι R (v 0) * (ι R (v 1) * ι R (v 2))

/-- The decomposition is triangular, so successively splitting off the
three coordinates detects every coefficient individually. -/
theorem split_block (d : Fin 3 → Dual R M) (v : Fin 3 → M)
    (hv : ∀ i j, d i (v j) = if i = j then 1 else 0)
    (x : Ext R M) (y z : Fin 3 → Ext R M) (w : Ext R M)
    (hx : ∀ i, contract (d i) x = 0) (hy : ∀ i j, contract (d i) (y j) = 0)
    (hz : ∀ i j, contract (d i) (z j) = 0) (hw : ∀ i, contract (d i) w = 0) :
    x + (ι R (v 0) * y 0 + ι R (v 1) * y 1 + ι R (v 2) * y 2) +
      ((ι R (v 1) * ι R (v 2)) * z 0 + (ι R (v 2) * ι R (v 0)) * z 1 +
        (ι R (v 0) * ι R (v 1)) * z 2) + vol v * w = 0 ↔
      x = 0 ∧ (∀ i, y i = 0) ∧ (∀ i, z i = 0) ∧ w = 0 := by
  rw [show x + _ + _ + vol v * w =
      ((x + ι R (v 2) * y 2) + ι R (v 1) * (y 1 + ι R (v 2) * z 0)) +
        ι R (v 0) * ((y 0 + ι R (v 2) * (-z 1)) + ι R (v 1) * (z 2 + ι R (v 2) * w)) by
          unfold vol
          rw [anti (v 2) (v 0)]
          noncomm_ring]
  have split (i : Fin 3) := split_direction (d i) (v i) (by simp [hv])
  rw [split 0, split 1, split 1, split 2, split 2, split 2, split 2]
  all_goals simp [contract_mul, hv, hx, hy, hz, hw, Fin.forall_fin_succ]
  tauto

end NcCubic.Degeneracy
