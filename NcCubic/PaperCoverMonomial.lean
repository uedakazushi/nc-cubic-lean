/- The comparison model for a quadratic complete intersection. -/
module
public import NcCubic.PaperThickeningBasis

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial FermatThickening

variable {K σ α τ : Type*} [Field K] (e : α ⊕ τ ≃ σ)

def activeSquares (i : α) : MvPolynomial σ K := X (e (.inl i)) ^ 2

def parameters (j : τ) : MvPolynomial σ K := X (e (.inr j))

def squareFiber (K : Type*) [Field K] : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range (activeSquares e)) ⊔ Ideal.span (Set.range (parameters e))

def forgetParameters : MvPolynomial σ K →ₐ[K] Transverse K α :=
  aeval ((Sum.elim (fun i => Ideal.Quotient.mk _ (X i)) 0) ∘ e.symm)

theorem forget_left (i : α) :
    forgetParameters e (X (e (.inl i)) : MvPolynomial σ K) = Ideal.Quotient.mk _ (X i) := by
  simp [forgetParameters]

theorem forget_right (j : τ) :
    forgetParameters e (X (e (.inr j)) : MvPolynomial σ K) = 0 := by
  simp [forgetParameters]

def squareProjection : (MvPolynomial σ K ⧸ squareFiber e K) →ₐ[K] Transverse K α := by
  have hk : squareFiber e K ≤ RingHom.ker (forgetParameters e (K := K)) := by
    rw [squareFiber, sup_le_iff, Ideal.span_le, Ideal.span_le, Set.range_subset_iff,
      Set.range_subset_iff]
    constructor
    · intro i
      change forgetParameters e (activeSquares e i : MvPolynomial σ K) = 0
      rw [activeSquares, map_pow, forget_left, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    · exact fun i => forget_right e i
  exact Ideal.Quotient.liftₐ _ (forgetParameters e) fun _ h => hk h

def squareInclusion : Transverse K α →ₐ[K] MvPolynomial σ K ⧸ squareFiber e K := by
  let f : MvPolynomial α K →ₐ[K] MvPolynomial σ K ⧸ squareFiber e K :=
    aeval (fun i => Ideal.Quotient.mk _ (X (e (.inl i))))
  have hk : squares K α ≤ RingHom.ker f := by
    rw [squares, Ideal.span_le, Set.range_subset_iff]
    intro i
    change f (X i ^ 2) = 0
    rw [map_pow, show f (X i) = _ from aeval_X _ _, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩)
  exact Ideal.Quotient.liftₐ _ f fun _ h => hk h

theorem squareInclusion_X (i : α) :
    squareInclusion e (K := K) (Ideal.Quotient.mk _ (X i)) =
      Ideal.Quotient.mk _ (X (e (.inl i))) :=
  aeval_X _ _

/-- Killing the parameters in the monomial model leaves exactly the square-zero
algebra of the active variables, for an arbitrary partition of the coordinates. -/
def squareFiberEquiv (K : Type*) [Field K] :
    (MvPolynomial σ K ⧸ squareFiber e K) ≃ₐ[K] Transverse K α := by
  refine AlgEquiv.ofAlgHom (squareProjection e) (squareInclusion e) ?_ ?_
  · apply Ideal.Quotient.algHom_ext K
    apply MvPolynomial.algHom_ext
    intro i
    change squareProjection e (squareInclusion e (K := K) (Ideal.Quotient.mk _ (X i))) =
      Ideal.Quotient.mk _ (X i)
    rw [squareInclusion_X]
    exact forget_left e i
  · apply Ideal.Quotient.algHom_ext K
    apply MvPolynomial.algHom_ext
    intro i
    change squareInclusion e (forgetParameters e (K := K) (X i)) = Ideal.Quotient.mk _ (X i)
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl i => rw [forget_left, squareInclusion_X]
    | inr j =>
      rw [forget_right, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨j,rfl⟩)

end NcCubic.Paper.CriticalCover
