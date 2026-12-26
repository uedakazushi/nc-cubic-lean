/- Generic smoothness for a linear family of polynomial systems,
calculated directly with Kähler differentials in characteristic zero.
A relation among the spatial derivatives at an arbitrary point over the
generic parameters yields the same relation on the parameter derivatives. -/
module

public import NcCubic.PaperZeroCIDifferentials
public import NcCubic.Statement

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero.Parametric
open MvPolynomial KaehlerDifferential

variable {σ ι τ : Type} [Fintype τ] {R L : Type}
    [CommRing R] [Algebra ℂ R] [Field L] [Algebra ℂ L]

def value (p : τ → R) (φ : MvPolynomial σ ℂ →ₐ[ℂ] R) (g : MvPolynomial σ ℂ)
    (u : τ → MvPolynomial σ ℂ) : R := φ g + ∑ t, p t * φ (u t)

def partialValue (p : τ → R) (φ : MvPolynomial σ ℂ →ₐ[ℂ] R) (g : MvPolynomial σ ℂ)
    (u : τ → MvPolynomial σ ℂ) (a : σ) : R :=
  value p φ (pderiv a g) (fun t => pderiv a (u t))

theorem value_D [Fintype σ] (p : τ → L) (φ : MvPolynomial σ ℂ →ₐ[ℂ] L)
    (g : MvPolynomial σ ℂ) (u : τ → MvPolynomial σ ℂ) :
    D ℂ L (value p φ g u) =
      (∑ a, partialValue p φ g u a • D ℂ L (φ (X a))) +
      ∑ t, φ (u t) • D ℂ L (p t) := by
  simp only [value, partialValue, map_add,map_sum,Derivation.leibniz, chain_D φ g, fun i => chain_D φ (u i),
    Finset.sum_add_distrib, add_smul, Finset.sum_smul, Finset.smul_sum,
    mul_smul, add_assoc]
  congr 2
  exact Finset.sum_comm

variable [Fintype ι] (G : ι → MvPolynomial σ ℂ) (U : ι → τ → MvPolynomial σ ℂ)

def ParameterRank : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (p : τ → L) (φ : MvPolynomial σ ℂ →ₐ[ℂ] L),
    (∃ a, φ (X a) ≠ 0) → (∀ i, value p φ (G i) (U i) = 0) →
    ∀ c : ι → L, (∀ t, ∑ i, c i * φ (U i t) = 0) → ∀ i, c i = 0

def GenericRank : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (p : τ → L) (φ : MvPolynomial σ ℂ →ₐ[ℂ] L),
    Function.Injective (aeval p : MvPolynomial τ ℂ →ₐ[ℂ] L) →
    (∃ a, φ (X a) ≠ 0) → (∀ i, value p φ (G i) (U i) = 0) →
    ∀ c : ι → L, (∀ a, ∑ i, c i * partialValue p φ (G i) (U i) a = 0) → ∀ i, c i = 0

theorem sum_swap {α β : Type} [Fintype α] [Fintype β] (c : α → L) (x : α → β → L)
    (y : β → Ω[L⁄ℂ]) :
    ∑ i, c i • ∑ a, x i a • y a = ∑ a, (∑ i, c i * x i a) • y a := by
  simp only [Finset.smul_sum,Finset.sum_smul,mul_smul]
  exact Finset.sum_comm

theorem generic [Fintype σ] (h : ParameterRank G U) : GenericRank G U := by
  intro L _ _ p φ hi hx hz c hc
  have he : ∑ i, c i • D ℂ L (value p φ (G i) (U i)) = 0 := by
    simp only [hz,map_zero,smul_zero,Finset.sum_const_zero]
  simp only [value_D, smul_add, Finset.sum_add_distrib] at he
  rw [sum_swap c (fun i a => partialValue p φ (G i) (U i) a) (fun a => D ℂ L (φ (X a))),
    sum_swap c (fun i t => φ (U i t)) (fun t => D ℂ L (p t))] at he
  simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at he
  have hl : LinearIndependent L (fun t => D ℂ L (p t)) := by
    simpa only [aeval_X] using independent_D _ hi
  rw [Fintype.linearIndependent_iff] at hl
  exact h L p φ hx hz c (hl (fun t => ∑ i, c i * φ (U i t)) he)

end NcCubic.Paper.ResidualZero.Parametric
