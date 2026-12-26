/- Ordered Plücker coordinates in the polynomial ring used to define
the full Schouten zero scheme. -/
module

public import NcCubic.PaperFermatPartition
public import NcCubic.PaperJacobiParameters
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial Geometry.KoszulCoordinates
open scoped Matrix
open JacobiEquations (basis Exterior parametersEquiv Variables)

abbrev Param (N : ℕ) := JacobiEquations.Parameters N ℂ
abbrev Triple (N : ℕ) := Fin 3 → Fin N
abbrev Frame (N : ℕ) (R : Type*) := Fin 3 → Fin N → R
abbrev FrameAlgebra (N : ℕ) := MvPolynomial (Fin 3 × Fin N) ℂ

variable {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def plucker (v : Frame N R) (i : Triple N) :=
  (Matrix.of (fun a b => v a (i b))).det

theorem map_plucker (g : R →+* S) (v : Frame N R) (i : Triple N) :
    g (plucker v i) = plucker (fun a b => g (v a b)) i :=
  g.map_det _

theorem plucker_zero_column (v : Frame N R) (i : Triple N) (b : Fin 3)
    (h : ∀ a, v a (i b) = 0) : plucker v i = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero b h

theorem plucker_repeat (v : Frame N R) (i : Triple N)
    {a b : Fin 3} (h : a ≠ b) (he : i a = i b) : plucker v i = 0 :=
  Matrix.det_zero_of_column_eq h (fun _ => by rw [Matrix.of_apply, Matrix.of_apply, he])

/-- The cubic determinantal relation also reconstructs a frame over
every nonzero Plücker chart. -/
theorem cramer_plucker (v : Frame N R) (i j : Triple N) :
    plucker (fun a k => plucker v (Function.update i a k)) j =
      plucker v i ^ 2 * plucker v j := by
  let A := Matrix.of fun a b => v a (i b)
  let B := Matrix.of fun a b => v a (j b)
  have hx : Matrix.of (fun a b => plucker v (Function.update i a (j b))) =
      A.adjugate * B := by
    ext a b
    change _ = (A.adjugate *ᵥ (fun c => v c (j b))) a
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.of_apply, plucker]
    apply congrArg Matrix.det
    ext c d
    by_cases h : d = a
    · subst d
      simp
    · simp [h, A]
  rw [plucker, hx, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]
  rfl

def u (i : Triple N) : Param N := JacobiEquations.universal N ℂ (i 0) (i 1) (i 2)

def sorted (s : Variables N) : Triple N := Set.powersetCard.ofFinEmbEquiv.symm s

theorem sorted_coefficient (s : Variables N) (x : Exterior N R) :
    coefficient (sorted s) x = (basis N R).repr x s := by
  rw [basis, exteriorPower.basis_repr_apply]
  suffices h : coefficient (sorted s) = exteriorPower.ιMultiDual R 3
      (Pi.basisFun R (Fin N)) s from DFunLike.congr_fun h x
  apply (basis N R).ext
  intro t
  simp only [basis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    coefficient_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply,
    Pi.basisFun_repr, sorted]

theorem u_eq (i : Triple N) :
    u i = ∑ s, C (coefficient i (basis N ℂ s)) * X s := by
  have hi : ![i 0,i 1,i 2] = i := by funext a; fin_cases a <;> rfl
  simp only [u, JacobiEquations.universal, JacobiEquations.ordered, hi]

theorem u_sorted (s : Variables N) : u (sorted s) = X s := by
  classical
  rw [u_eq]
  simp [sorted_coefficient, Finsupp.single_apply]

variable [Algebra ℂ R]

theorem u_eval (x : Param N →ₐ[ℂ] R) (i : Triple N) :
    x (u i) = coefficient i (parametersEquiv N ℂ R x) := by
  have h := JacobiEquations.universal_specialize x
  have hi : ![i 0,i 1,i 2] = i := by funext a; fin_cases a <;> rfl
  have he := congrFun (congrFun (congrFun h (i 0)) (i 1)) (i 2)
  simp only [JacobiEquations.ordered, hi] at he
  exact he

theorem algHom_ext {x y : Param N →ₐ[ℂ] R} (h : ∀ i, x (u i) = y (u i)) : x = y := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [← u_sorted]
  exact h _

/-- A single decomposable trivector gives the indicated point. -/
def volume (v : Frame N R) : Param N →ₐ[ℂ] R :=
  (parametersEquiv N ℂ R).symm (exteriorPower.ιMulti R 3 v)

theorem volume_u (v : Frame N R) (i : Triple N) : volume v (u i) = plucker v i := by
  rw [u_eval, volume, Equiv.apply_symm_apply, coefficient_ιMulti]
  rfl

end NcCubic.Paper.Fermat
