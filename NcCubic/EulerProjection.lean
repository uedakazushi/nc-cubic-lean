/- Split projection on exterior algebras and vanishing after projectivization. -/
module
public import NcCubic.ExteriorSplit
import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open Module ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def project (v : M) (d : Dual R M) : M →ₗ[R] M :=
  LinearMap.id - d.smulRight v

theorem project_apply (v : M) (d : Dual R M) (y : M) :
    project v d y = y - d y • v := rfl

/-- Rank-one change of variables in the full exterior algebra. -/
theorem map_project (v : M) (d : Dual R M) (z : Ext R M) :
    map (project v d) z = z - ι R v * contract d z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, show contract d (algebraMap R (Ext R M) r) = 0 from
      CliffordAlgebra.contractLeft_algebraMap _ _ _, mul_zero, sub_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, map_add, mul_add]
    abel
  | ι_mul z w ih =>
    change map (project v d) (ι R w * z) = ι R w * z - ι R v * contract d (ι R w * z)
    rw [map_mul, map_apply_ι, project_apply, map_sub, map_smul, ih,
      contract_mul, sub_mul, mul_sub, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
      double, smul_zero, mul_smul_comm, anti_tail w v]
    abel

theorem euler_map_project (v : M) (d : Dual R M) (z : Ext R M) :
    ι R v * map (project v d) z = ι R v * z := by
  rw [map_project, mul_sub, double, sub_zero]

/-- The Euler wedge and the quotient exterior power have identical
vanishing tests over every coefficient ring admitting the given chart. -/
theorem project_zero_iff (v : M) (d : Dual R M) (h : d v = 1) (z : Ext R M) :
    map (project v d) z = 0 ↔ ι R v * z = 0 := by
  constructor
  · intro hz
    rw [← euler_map_project v d z, hz, mul_zero]
  · intro hz
    have h0 := congrArg (contract d) hz
    rw [contract_mul, h, one_smul, map_zero] at h0
    rw [map_project]
    exact h0

theorem project_pow_zero_iff (v : M) (d : Dual R M) (h : d v = 1) (z : Ext R M) (j : ℕ) :
    (map (project v d) z) ^ j = 0 ↔ ι R v * z ^ j = 0 := by
  rw [← map_pow, project_zero_iff v d h]

/-- A split inclusion induces a split inclusion of full exterior algebras. -/
theorem map_injective_of_leftInverse {N : Type*} [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (h : Function.LeftInverse p i) :
    Function.Injective (map i) := by
  apply Function.LeftInverse.injective (g := map p)
  intro x
  have e : (map p).comp (map i) = AlgHom.id R (Ext R M) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro u
    change map p (map i (ι R u)) = ι R u
    rw [map_apply_ι, map_apply_ι, h u]
  exact DFunLike.congr_fun e x

end NcCubic.Degeneracy
