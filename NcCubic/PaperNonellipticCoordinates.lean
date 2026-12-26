/- Identifying the 35 coordinates used by the minor with the universal
exterior parameter space and its unreduced Schouten ideal. -/
module

public import NcCubic.PaperJacobiParameters
public import NcCubic.PaperMinor
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial

abbrev Vars := JacobiEquations.Variables 7
abbrev Param := JacobiEquations.Parameters 7 ℂ

def orderedTriple (c : Col) : Fin 3 ↪o Index :=
  OrderEmbedding.ofStrictMono ![(triple c).1,(triple c).2.1,(triple c).2.2] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact (triple_sorted c).1
    · exact (triple_sorted c).2)

/-- The signed determinant used the lexicographic order on the
increasing triples. These are exactly the increasing exterior indices. -/
def label : Col ≃ Vars :=
  Equiv.ofBijective (fun c => Set.powersetCard.ofFinEmbEquiv (orderedTriple c)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro c d h
      have he : orderedTriple c = orderedTriple d := Set.powersetCard.ofFinEmbEquiv.injective h
      apply triple_injective
      exact Prod.ext (congrArg (· 0) he) (Prod.ext (congrArg (· 1) he) (congrArg (· 2) he))
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      decide)

theorem basis_label (c : Col) :
    exteriorTrivectorEquiv 7 (JacobiEquations.basis 7 ℂ (label c)) = volume c := by
  have h : Set.powersetCard.ofFinEmbEquiv.symm (label c) = orderedTriple c :=
    Equiv.symm_apply_apply _ _
  rw [JacobiEquations.basis, exteriorPower.basis_apply, exteriorPower.ιMulti_family, h,
    volume]
  congr 2
  funext i
  fin_cases i <;> simp [orderedTriple, frame]

def atPoint (v : Col → ℂ) : Param →ₐ[ℂ] ℂ :=
  aeval (v ∘ label.symm)

@[simp] theorem atPoint_X (v : Col → ℂ) (c : Col) : atPoint v (X (label c)) = v c := by
  simp [atPoint]

theorem exterior_atPoint (v : Col → ℂ) :
    exteriorTrivectorEquiv 7 (JacobiEquations.parametersEquiv 7 ℂ ℂ (atPoint v)) =
      tensor v := by
  change exteriorTrivectorEquiv 7 ((JacobiEquations.basis 7 ℂ).equivFun.symm
    (fun s => atPoint v (X s))) = _
  rw [Module.Basis.equivFun_symm_apply, map_sum, ← Equiv.sum_comp label]
  simp only [map_smul, atPoint_X, basis_label, tensor_apply]

/-- The fixed base change of the actual self-bracket equations. -/
def poissonIdeal (ε : Kind) : Ideal Param :=
  JacobiEquations.universalIdeal (cubic ε)

def selfCoeff (ε : Kind) (s : JacobiEquations.Index 7) : Param :=
  JacobiEquations.equation (map C (cubic ε)) (JacobiEquations.universal 7 ℂ) s

theorem selfCoeff_mem (ε : Kind) (s : JacobiEquations.Index 7) :
    selfCoeff ε s ∈ poissonIdeal ε :=
  Ideal.subset_span (Set.mem_range_self _)

theorem selfCoeff_atPoint (ε : Kind) (v : Col → ℂ) (i j k : Index) (d : Index →₀ ℕ) :
    atPoint v (selfCoeff ε ((i,j,k),d)) =
      let J := jacobiArray (contractionCoefficients (cubic ε) (tensor v)) i j k
      (J + J).coeff d := by
  change (atPoint v).toRingHom _ = _
  have hc : (atPoint v).toRingHom.comp C = RingHom.id ℂ :=
    RingHom.ext fun a => (atPoint v).commutes a
  rw [selfCoeff, ← JacobiEquations.equation_map,
    JacobiEquations.universal_specialize, map_map, hc, map_id,
    JacobiEquations.ordered_complex, exterior_atPoint]
  rfl

theorem poissonIdeal_atPoint (ε : Kind) (v : Col → ℂ) :
    poissonIdeal ε ≤ RingHom.ker (atPoint v).toRingHom ↔
      SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients (cubic ε) (tensor v))) := by
  have h := JacobiEquations.universalIdeal_complex_iff (cubic ε)
    (JacobiEquations.parametersEquiv 7 ℂ ℂ (atPoint v))
  rw [Equiv.symm_apply_apply, exterior_atPoint] at h
  exact h

def member (w : Fin 2 → ℂ) := w 0 • volume 0 + w 1 • volume 31

theorem tensor_planeMap (w : Fin 2 → ℂ) : tensor (planeMap w) = member w := by
  have h : planeMap w = w 0 • (Pi.single 0 1 : Col → ℂ) + w 1 • (Pi.single 31 1 : Col → ℂ) :=
    rfl
  rw [h, map_add, map_smul, map_smul, tensor_basis, tensor_basis, member]

def v₀ : Col → ℂ := planeMap ![1,1]

@[simp] theorem tensor_v₀ : tensor v₀ = P₀ := by
  rw [v₀, tensor_planeMap, member]
  simp [P₀]

end NcCubic.Paper.Nonelliptic
