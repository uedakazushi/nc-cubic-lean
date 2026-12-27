/- Geometric meaning of the four rank columns of the comparison
table. The rank holds on a principal open with dense complex points
in the component. -/
module
public import NcCubic.PaperFermatSchemeTable
public import NcCubic.PaperFermatRank

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Table
open AlgebraicGeometry MvPolynomial Geometry JacobiRestriction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000

variable {n : ℕ} (hn : 3 ≤ n)

abbrev Component (n : ℕ) := ↥(irreducibleComponents (PrimeSpectrum (Fixed (n+2))))

def rank (Z : Component n) :=
  2 * count ((componentEquiv (Nat.add_le_add_right hn 2 : 5 ≤ n+2)).symm Z)

theorem generic_rank (Z : Component n) :
    ∃ a : Fixed (n+2),
      let U := Z.val ∩ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (Fixed (n+2))))
      closure (complexPoint '' {x | complexPoint x ∈ U}) = Z.val ∧
      ∀ x, complexPoint x ∈ U →
        ChartEvaluation.GenericRanks (inclusion n) (cubic (n+2)) (tensor x) (homogeneous _)
          (cubicIdeal n) (contractionProjectiveBracket (cubic (n+2)) (tensor x) (homogeneous _))
          (algebraicBivectorBracket (structureMap n) (realize hn (tensor x))) (rank hn Z) := by
  let e := componentEquiv (by omega : 5 ≤ n+2)
  obtain ⟨ρ,rfl⟩ := e.surjective Z
  have hr : rank hn (e ρ) = 2 * count ρ := congrArg (fun p => 2 * count p) (e.symm_apply_apply ρ)
  rw [hr]
  exact ⟨fixedQuotient _ (pivotProduct ρ),dense_complex _ ρ,rank_at hn ρ⟩

theorem rank_count (k : ℕ) :
    Nat.card {Z : Component n // rank hn Z = 2*k} = restrictedStirling (n+2) k := by
  let e := componentEquiv (by omega : 5 ≤ n+2)
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e (fun ρ => ?_)
  change count ρ = k ↔ 2 * count (e.symm (e ρ)) = 2*k
  rw [e.symm_apply_apply]
  omega

theorem scheme_interpret :
    schemeRow (n+2) =
      [Nat.card {Z : Component n // rank hn Z = 2},Nat.card {Z : Component n // rank hn Z = 4},
       Nat.card {Z : Component n // rank hn Z = 6},Nat.card {Z : Component n // rank hn Z = 8},
       Nat.card (Component n)] := by
  rw [schemeRow,← rank_count hn 1,← rank_count hn 2,← rank_count hn 3,← rank_count hn 4]

theorem ranks_allowed (hu : n ≤ 10) (Z : Component n) :
    rank hn Z ∈ ({2,4,6,8} : Finset ℕ) := by
  let ρ := (componentEquiv (by omega : 5 ≤ n+2)).symm Z
  have hl : 1 ≤ count ρ := parts_pos ρ (by omega)
  have hb : 3 * count ρ ≤ n+2 := parts_le ρ
  change 2 * count ρ ∈ ({2,4,6,8} : Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end NcCubic.Paper.Fermat.Table
