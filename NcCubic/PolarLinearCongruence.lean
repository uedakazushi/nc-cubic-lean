/- Preserving the residue matrix in the finite system keeps the
resulting coordinate change invertible. -/
module
public import NcCubic.PolarLinearForm
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.FiniteSystem
open Family IsLocalRing
variable {N : ℕ} {A : Type} [CommRing A] (e : A →+* ℂ)

def fixed (N : ℕ) : Submodule A (Input N A) where
  carrier := {x | ∀ i j, e (x.1 i j) = 0}
  zero_mem' := by intro i j; exact map_zero e
  add_mem' := by
    intro x y hx hy i j
    rw [Prod.fst_add,Matrix.add_apply,map_add,hx i j,hy i j,add_zero]
  smul_mem' := by
    intro t x hx i j
    rw [Prod.smul_fst,Matrix.smul_apply,smul_eq_mul,map_mul,hx i j,mul_zero]

theorem fixed_iff (x : Input N A) :
    ((1,0) : Input N A) - x ∈ fixed e N ↔ x.1.map e = 1 := by
  have h : (1 : Mat N A).map e = 1 := Matrix.map_one e (map_zero e) (map_one e)
  rw [← h]
  change (∀ i j, e ((1 : Mat N A) i j - x.1 i j) = 0) ↔ _
  simp only [map_sub,sub_eq_zero]
  constructor
  · intro he
    ext i j
    exact (he i j).symm
  · intro he i j
    exact (congrFun (congrFun he i) j).symm

theorem matrix_unit [IsLocalRing A] (hj : RingHom.ker e = maximalIdeal A)
    (x : Input N A) (hx : ((1,0) : Input N A) - x ∈ fixed e N) : IsUnit x.1 := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← notMem_maximalIdeal,← hj,RingHom.mem_ker,RingHom.map_det,RingHom.mapMatrix_apply,
    (fixed_iff e x).mp hx,Matrix.det_one]
  exact one_ne_zero

end NcCubic.Paper.Moving.FiniteSystem
