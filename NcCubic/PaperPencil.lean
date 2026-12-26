/- A-v66, Lemma pg-nondegenerate-pencil. -/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Complex.Basic
public import NcCubic.NondegenerateForm

@[expose] public section
namespace NcCubic.Paper

/-- Basepoint freeness means that no nonzero vector is isotropic for every
member of the system. This also covers the empty projective space. -/
def PencilStatement : Prop :=
  ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L : Submodule ℂ (LinearMap.BilinForm ℂ W)),
    (∀ H ∈ L, H.IsSymm) →
    (∀ v : W, v ≠ 0 → ∃ H ∈ L, H v v ≠ 0) →
    ∃ B ∈ L, B.Nondegenerate

theorem pencil : PencilStatement := by
  intro W _ _ _ L hsym hfree
  exact NondegenerateForm.exists_nondegenerate L hsym hfree

end NcCubic.Paper
