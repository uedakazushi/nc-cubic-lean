/- A-v66, observation following prop:pg-casimir. Polynomial combinations of
the passive coordinates, the individual block potentials and F are central. -/
module
public import NcCubic.PaperCasimirLinear
public import NcCubic.BlockContraction

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open MvPolynomial
variable {N k m : ℕ}

theorem central_right (F : CubicPolynomial N) (P : Trivector N)
    {G : CubicPolynomial N} (hG : Central F P G) (H : CubicPolynomial N) :
    bracketFromCoefficients (contractionCoefficients F P) H G = 0 := by
  rw [bracket_skew _ (contraction_skew F P), hG, neg_zero]

def center (F : CubicPolynomial N) (P : Trivector N) : Subalgebra ℂ (CubicPolynomial N) where
  carrier := {G | Central F P G}
  zero_mem' := by
    intro H
    simp [bracketFromCoefficients]
  one_mem' := by
    intro H
    simp [bracketFromCoefficients]
  add_mem' := by
    intro G G' h h' H
    rw [bracket_skew _ (contraction_skew F P), bracket_add_right, central_right F P h,
      central_right F P h', add_zero, neg_zero]
  mul_mem' := by
    intro G G' h h' H
    rw [bracket_skew _ (contraction_skew F P), bracket_leibniz_right, central_right F P h,
      central_right F P h', zero_mul, mul_zero, add_zero, neg_zero]
  algebraMap_mem' := by
    intro c H
    rw [bracket_skew _ (contraction_skew F P), algebraMap_eq, bracket_constant_right, neg_zero]

variable (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))
  (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ)

/-- Each potential is transported back to the original polynomial ring
using the same basis isomorphism as in the normal form. -/
def potential (s : Fin k) := (polynomialBasisEquiv b).symm (rename (blockVariable s) (f s))

theorem u_transport (j : Fin m) : polynomialInBasis (u b j) b = X (Sum.inr j) := by
  have he : u b j = (polynomialBasisEquiv b).symm (X (Sum.inr j)) := by
    change u b j = polynomialFromBasis b (X (Sum.inr j))
    rw [polynomialFromBasis, aeval_X]
    rfl
  rw [he]
  exact (polynomialBasisEquiv b).apply_symm_apply _

theorem potential_in_block (s : Fin k) (H : MvPolynomial (BlockIndex k m) ℂ) :
    JacobianBlocks.blockBracket f (rename (blockVariable s) (f s)) H = 0 := by
  unfold JacobianBlocks.blockBracket JacobianBlocks.sumBracket
  apply Finset.sum_eq_zero
  intro t _
  by_cases he : t = s
  · subst t
    exact Jacobian.potential_casimir _ _ _ _ _
  · simp [Jacobian.bracket, JacobianBlocks.block_independent t s he]

variable (F : CubicPolynomial N) (P : Trivector N)
  (hP : HasBlockTrivector P b) (hF : polynomialInBasis F b = ∑ s, rename (blockVariable s) (f s))

include hP hF in
theorem u_central (j : Fin m) : Central F P (u b j) := by
  intro H
  apply (polynomialBasisEquiv b).injective
  rw [map_zero, polynomialBasisEquiv_apply, normalForm_bracket_covariance F P b f hP hF,
    u_transport, JacobianBlocks.block_center_central]

include hP hF in
theorem potential_central (s : Fin k) : Central F P (potential b f s) := by
  intro H
  apply (polynomialBasisEquiv b).injective
  rw [map_zero, polynomialBasisEquiv_apply, normalForm_bracket_covariance F P b f hP hF]
  have he : polynomialInBasis (potential b f s) b = rename (blockVariable s) (f s) :=
    (polynomialBasisEquiv b).apply_symm_apply _
  rw [he, potential_in_block]

include hP hF in
theorem block_adjoin_le_center :
    Algebra.adjoin ℂ (Set.range (u b) ∪ Set.range (potential b f) ∪ {F}) ≤ center F P := by
  apply Algebra.adjoin_le
  rintro G ((⟨j,rfl⟩|⟨s,rfl⟩)|h)
  · exact u_central b f F P hP hF j
  · exact potential_central b f F P hP hF s
  · rw [Set.mem_singleton_iff] at h
    subst G
    exact fun H => contraction_potential_casimir F H P

end NcCubic.Paper.Casimir
