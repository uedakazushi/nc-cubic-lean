/- Adapt a volume form to an independent family of covectors. -/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open Module Matrix

variable {I J L σ : Type} [Fintype I] [Fintype J] [Fintype σ]

theorem extendRows (v : I → σ → ℂ) (hv : LinearIndependent ℂ v)
    (hc : Fintype.card I + Fintype.card J = Fintype.card σ) :
    ∃ B : Basis (I ⊕ J) ℂ (σ → ℂ), ∀ i, B (.inl i) = v i := by
  classical
  let B := Basis.sumExtend hv
  let K := ↥(Basis.sumExtendIndex hv)
  have h : Finite (I ⊕ K) := B.linearIndependent.finite
  have : Finite K := Finite.of_injective (Sum.inr : K → I ⊕ K) Sum.inr_injective
  let : Fintype K := Fintype.ofFinite _
  have hk : Fintype.card K = Fintype.card J := by
    apply Nat.add_left_cancel (n := Fintype.card I)
    rw [hc,← Fintype.card_sum,← finrank_eq_card_basis B,finrank_pi]
  let e : K ≃ J := Fintype.equivOfCardEq hk
  refine ⟨B.reindex (Equiv.sumCongr (Equiv.refl I) e),fun i => ?_⟩
  rw [Basis.reindex_apply]
  change Basis.sumExtend hv (.inl i) = v i
  unfold Basis.sumExtend
  rw [Basis.reindex_apply,Basis.extend_apply_self]
  rfl

variable [DecidableEq σ] [Fintype L] [DecidableEq L]

def columns (B : Basis L ℂ (σ → ℂ)) : Basis L ℂ (σ → ℂ) :=
  B.dualBasis.map (dotProductEquiv ℂ σ).symm

theorem columns_repr (B : Basis L ℂ (σ → ℂ)) (v : σ → ℂ) (i : L) :
    (columns B).repr v i = B i ⬝ᵥ v := by
  rw [columns,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,
    Basis.dualBasis_repr,dotProductEquiv_apply_apply,dotProduct_comm]

theorem columns_pair (B : Basis L ℂ (σ → ℂ)) (i j : L) :
    B i ⬝ᵥ columns B j = if i = j then 1 else 0 := by
  rw [← columns_repr,Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

theorem volume (D B : Basis L ℂ (σ → ℂ)) (v : L → σ → ℂ) :
    D.det v = D.det (columns B) * (Matrix.of fun i j => B i ⬝ᵥ v j).det := by
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det (columns B) D.det]
  rw [_root_.smul_apply,smul_eq_mul,Basis.det_apply (columns B)]
  congr 2
  ext i j
  rw [Basis.toMatrix_apply,columns_repr,Matrix.of_apply]

end NcCubic.Paper.Adjunction

namespace NcCubic.Paper.Adjunction
open Module Matrix
variable {I J σ : Type} [Fintype I] [Fintype J] [Fintype σ]
    [DecidableEq I] [DecidableEq J] [DecidableEq σ]

def pairing (G W : I → σ → ℂ) : Matrix I I ℂ := Matrix.of fun i j => G i ⬝ᵥ W j

theorem normal (D : Basis (I ⊕ J) ℂ (σ → ℂ)) (G : I → σ → ℂ)
    (hg : LinearIndependent ℂ G) :
    ∃ R : I → σ → ℂ, pairing G R = 1 ∧
      ∀ (V : J → σ → ℂ), (∀ i j, G i ⬝ᵥ V j = 0) → ∀ W,
        D.det (Sum.elim W V) = (pairing G W).det * D.det (Sum.elim R V) := by
  obtain ⟨B,hB⟩ := extendRows G hg (J := J) (by
    rw [← Fintype.card_sum,← finrank_eq_card_basis D,finrank_pi])
  let R := columns B ∘ Sum.inl
  have hr : pairing G R = 1 := by
    ext i j
    rw [pairing,Matrix.of_apply,← hB]
    simp [R,columns_pair,Matrix.one_apply]
  refine ⟨R,hr,?_⟩
  intro V hv W
  let N := Matrix.of fun i j => B (.inr i) ⬝ᵥ V j
  have he (U : I → σ → ℂ) :
      D.det (Sum.elim U V) = D.det (columns B) * ((pairing G U).det * N.det) := by
    rw [volume D B]
    let C := Matrix.of fun i j => B (.inr i) ⬝ᵥ U j
    rw [← det_fromBlocks_zero₁₂ _ C]
    congr 2
    ext (i|i) (j|j) <;> simp [pairing,N,C,hB,hv]
  rw [he,he,hr,det_one]
  ring

end NcCubic.Paper.Adjunction
