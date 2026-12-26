/- Maximize the rank of the direct sum of the full Hessian and
its restriction to the proposed plane. This gives simultaneous
pencil tests for the two differently sized matrices. -/
module

public import NcCubic.PaperHessianPencil
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.SuccPred.Archimedean

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Tensor (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V →ₗ[ℂ] Dual ℂ V

variable (T : Tensor V) (P : Submodule ℂ V)

/-- Symmetry, basepoint freeness, and the rank condition in ambient space. -/
structure Cubic : Prop where
  swap : ∀ x y, T x y = T y x
  flip : ∀ x y z, T x y z = T x z y
  free : ∀ x, T x x = 0 → x = 0

structure Plane : Prop where
  dim : finrank ℂ P = 3
  bound : ∀ y ∈ P, finrank ℂ (T y).range ≤ 3

structure Maximal (x : V) : Prop where
  mem : x ∈ P
  full : ∀ y ∈ P, Test (T x) (T y)
  restricted : ∀ y ∈ P, Test ((T x).domRestrict P) ((T y).domRestrict P)

variable [FiniteDimensional ℂ V]

theorem maximal : ∃ x, Maximal T P x := by
  let D (x) := (T x).prodMap ((T x).domRestrict P)
  let A := Set.range fun x : P => finrank ℂ (D x).range
  have hb : BddAbove A := by
    refine ⟨finrank ℂ (Dual ℂ V × Dual ℂ V),?_⟩
    rintro _ ⟨x,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨_,⟨x,rfl⟩,h⟩ := hb.exists_isGreatest_of_nonempty (Set.range_nonempty _)
  have hm (y : V) (hy : y ∈ P) : Test (D x) (D y) := by
    apply test_of_maximal
    intro t
    have he : D x + t • D y = D (x+t • y) := by
      apply LinearMap.ext
      rintro ⟨u,v⟩
      simp [D]
    rw [he]
    exact h ⟨⟨_,P.add_mem x.property (P.smul_mem t hy)⟩,rfl⟩
  refine ⟨x,x.property,?_,?_⟩
  · intro y hy v hv
    have he : (v,0) ∈ (D x).range := by
      apply hm y hy
      intro t ht
      obtain ⟨u,hu⟩ := hv t ht
      refine ⟨(u,0),?_⟩
      rw [LinearMap.add_apply,LinearMap.smul_apply] at hu
      simp [D,hu]
    unfold D at he
    rw [range_prodMap] at he
    exact he.1
  · intro y hy v hv
    have he : (0,v) ∈ (D x).range := by
      apply hm y hy
      intro t ht
      obtain ⟨u,hu⟩ := hv t ht
      refine ⟨(0,u),?_⟩
      simp [D] at hu ⊢
      exact hu
    unfold D at he
    rw [range_prodMap] at he
    exact he.2

end NcCubic.Paper.HessianPlane
