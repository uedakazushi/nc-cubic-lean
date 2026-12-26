/- A finite-dimensional space of global derivations which has generic
rank at least two supplies a nonzero Poisson tensor. This argument bypasses
any classification or splitting theorem for homogeneous spaces. -/
module
public import NcCubic.PaperHomogeneousFields
public import NcCubic.PaperHomogeneousEigen
public import NcCubic.PaperToricPoisson
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
attribute [local instance] fieldScalars

/-- The kernel of exterior multiplication with a fixed derivation, read
directly as determinants of the actions on the structure sheaf. -/
def parallel (D : Fields f) : Submodule ℂ (Fields f) where
  carrier := {E | ∀ (U : X.Opens) (a b : Γ(X,U)), det (act D U) (act E U) a b = 0}
  zero_mem' := by intro U a b; simp [det,act_zero]
  add_mem' := by
    intro E F hE hF U a b
    have he := hE U a b
    have hf := hF U a b
    simp only [det,act_add] at he hf ⊢
    rw [mul_add,add_mul,add_sub_add_comm,he,hf,add_zero]
  smul_mem' := by
    intro c E hE U a b
    have he := hE U a b
    simp only [det,act_smul] at he ⊢
    rw [mul_left_comm, mul_assoc, ← mul_sub, he,mul_zero]

theorem not_parallel (D E : Fields f) : E ∉ parallel D ↔ Independent D E := by
  change (¬ ∀ (U : X.Opens) (a b : Γ(X,U)), det (act D U) (act E U) a b = 0) ↔ _
  simp only [not_forall,Independent]

theorem det_jacobi_eigen {A : Type} [CommRing A] (d e : Derivation ℤ A A) (r : A)
    (h : ∀ a b, d a * (d (e b) - e (d b)) - (d (e a) - e (d a)) * d b =
      r * det d e a b) (a b c : A) :
    det d e a (det d e b c) + det d e b (det d e c a) + det d e c (det d e a b) = 0 := by
  calc
    _ = -(e a * (d b * (d (e c) - e (d c)) - (d (e b) - e (d b)) * d c) +
      e b * (d c * (d (e a) - e (d a)) - (d (e c) - e (d c)) * d a) +
      e c * (d a * (d (e b) - e (d b)) - (d (e a) - e (d a)) * d b)) := by
        simp only [det,map_sub,Derivation.leibniz,smul_eq_mul]
        ring
    _ = 0 := by rw [h,h,h]; simp only [det]; ring

theorem jacobi_mod_parallel (D E : Fields f) (c : ℂ) (h : ad D E - c • E ∈ parallel D) :
    BivectorSatisfiesJacobi f (wedge D E) := by
  intro U a b d
  simp only [wedge_apply]
  apply det_jacobi_eigen _ _ (AffineSmoothness.coefficientMap f U c)
  intro x y
  have he := h U x y
  simp only [det,act_sub,ad_apply,act_smul] at he ⊢
  rw [← sub_eq_zero,← he]
  ring

theorem poisson_of_independent [FiniteDimensional ℂ (Fields f)] {D E : Fields f}
    (h : Independent D E) : HasPoisson f := by
  obtain ⟨F,c,hF,hc⟩ := Homogeneous.eigen_mod (ad D) (parallel D)
    ((not_parallel _ _).mpr h)
  exact hasPoisson ((not_parallel _ _).mp hF) (jacobi_mod_parallel D F c hc)

end NcCubic.Paper.VectorFields
