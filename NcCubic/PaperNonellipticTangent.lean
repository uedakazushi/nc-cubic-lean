/- The tangent equations of the universal self-bracket scheme at P₀.
The gradient syzygy argument is applied to the actual linear coefficient
of the dual-number specialization of each Jacobiator. -/
module

public import NcCubic.PaperNonellipticCoordinates
public import NcCubic.PaperNonellipticDual
public import NcCubic.GradientRegularity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial

def atJet (v : Col → ℂ) : Param →ₐ[ℂ] Dual :=
  aeval fun i => jet (v₀ (label.symm i)) (v (label.symm i))

@[simp] theorem atJet_X (v : Col → ℂ) (c : Col) :
    atJet v (X (label c)) = jet (v₀ c) (v c) := by simp [atJet]

@[simp] theorem atJet_fst (v : Col → ℂ) (p : Param) :
    (atJet v p).fst = atPoint v₀ p := by
  have h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (atJet v) = atPoint v₀ := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨c,rfl⟩ := label.surjective i
    simp
  exact DFunLike.congr_fun h p

/-- No tangent vectors are lost by using the 35 increasing coordinates. -/
theorem atJet_surjective (f : Param →ₐ[ℂ] Dual)
    (hf : ∀ p, (f p).fst = atPoint v₀ p) : ∃! v, atJet v = f := by
  refine ⟨fun c => (f (X (label c))).snd, ?_, ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨c,rfl⟩ := label.surjective i
    rw [atJet_X, ← atPoint_X v₀ c, ← hf, jet_eta]
  · rintro v rfl
    funext c
    simp

def residual (ε : Kind) (i : Col) : (Row → ℂ) →ₗ[ℂ] CubicPolynomial 7 where
  toFun x := ∑ a, pderiv a (cubic ε) * ∑ ℓ, X ℓ * C (x (i,a,ℓ))
  map_add' := by
    intro x y
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    simp only [Finset.smul_sum, MvPolynomial.smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    ring

theorem residual_injective (ε : Kind) (x : Row → ℂ)
    (hx : ∀ i, residual ε i x = 0) : x = 0 := by
  funext ⟨i,a,ℓ⟩
  let A : Index → CubicPolynomial 7 := fun b => ∑ r, X r * C (x (i,b,r))
  have hd (b : Index) : (A b).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro r _
    rw [mul_comm]
    exact isHomogeneous_C_mul_X _ _
  have he : ∑ b, A b * pderiv b (cubic ε) = 0 := by
    simp_rw [mul_comm (A _)]
    exact hx i
  have hz := GradientRegularity.cubic_linear_syzygy_zero (cubic ε) (cubic_homogeneous ε)
    (isolated ε) A (fun b => (hd b).totalDegree_le) he
  have h := congrArg (eval (Pi.single ℓ 1)) (congrFun hz a)
  simpa [A, Pi.single_apply] using h

def columnDerivative (ε : Kind) (v : Col → ℂ) : Row → ℂ := (complexMatrix ε).mulVec v

theorem residual_expansion (ε : Kind) (v : Col → ℂ) (i : Col) (t : ℂ) :
    jacobiArray (contractionCoefficients (cubic ε) (tensor (v₀ + t • v)))
      (triple i).1 (triple i).2.1 (triple i).2.2 =
    residual ε i (equation ε P₀) + t • residual ε i (columnDerivative ε v) +
      t ^ 2 • residual ε i (equation ε (tensor v)) := by
  rw [map_add, map_smul, tensor_v₀, jacobi_equations]
  have h : equation ε (P₀ + t • tensor v) =
      equation ε P₀ + t • columnDerivative ε v + t ^ 2 • equation ε (tensor v) :=
    funext fun row => matrix_linearization ε v row t
  rw [h, ← map_smul, ← map_smul, ← map_add, ← map_add]
  rfl

theorem selfCoeff_atJet (ε : Kind) (v : Col → ℂ) (i : Col) (d : Index →₀ ℕ) :
    atJet v (selfCoeff ε (triple i,d)) =
    jet (2 * (residual ε i (equation ε P₀)).coeff d)
      (2 * (residual ε i (columnDerivative ε v)).coeff d) := by
  apply jet_eval _ (v₀ ∘ label.symm) (v ∘ label.symm) _ _
    (2 * (residual ε i (equation ε (tensor v))).coeff d)
  intro t
  have h : (fun i => (v₀ ∘ label.symm) i + (v ∘ label.symm) i * t) =
      (v₀ + t • v) ∘ label.symm := by
    funext i
    simp [mul_comm]
  rw [h]
  change atPoint (v₀ + t • v)
    (selfCoeff ε (((triple i).1,(triple i).2.1,(triple i).2.2),d)) = _
  rw [selfCoeff_atPoint]
  simp only [residual_expansion, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

theorem tangent_le (ε : Kind) (v : Col → ℂ)
    (h : poissonIdeal ε ≤ RingHom.ker (atJet v).toRingHom) : v ∈ plane ℂ := by
  rw [← complex_kernel ε, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  apply residual_injective ε
  intro i
  apply MvPolynomial.ext
  intro d
  have he : atJet v (selfCoeff ε (triple i,d)) = 0 := h (selfCoeff_mem ε _)
  rw [selfCoeff_atJet] at he
  have hd := congrArg TrivSqZeroExt.snd he
  simpa [columnDerivative] using hd

end NcCubic.Paper.Nonelliptic
