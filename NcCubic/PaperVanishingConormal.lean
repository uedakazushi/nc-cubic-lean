/- The conormal equations give all relations on tensors after
multiplication by each maximal Jacobian minor. -/
module

public import NcCubic.PaperVanishingContract

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial Matrix
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n p : ℕ} (Z : Variety r n)
    {ι κ : Type} [Fintype ι]

def action (p : ℕ) (M : Matrix ι κ (S r)) :
    (ι → Z.tensors p) →ₗ[S r] (κ → Z.tensors p) where
  toFun u j := ∑ i, M i j • u i
  map_add' _ _ := by
    ext j
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' f u := by
    ext j
    simp [Finset.smul_sum,smul_comm f]

theorem action_eval (M : Matrix ι κ (S r)) (u : ι → Z.tensors p) (a : Z.Args p) :
    (fun j => (Z.action p M u j).val a) =
      (fun i => (u i).val a) ᵥ* M.map (eval a.x.coord) := by
  ext j
  simp [action,Finset.sum_apply,smul_value,vecMul,dotProduct,mul_comm]

abbrev relations (p : ℕ) := Z.action p Z.jac

theorem relations_injective (p : ℕ) : Function.Injective (Z.relations p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  funext i
  apply Subtype.ext
  funext a
  apply full_rank a.x (fun k => (u k).val a) _ i
  intro j
  have h := congrFun (Z.action_eval Z.jac u a).symm j
  rw [show Z.action p Z.jac u = 0 from hu] at h
  exact h

theorem contract_relations (u : Z.Index → Z.tensors p) :
    Z.contract p (Z.relations p u) = 0 := by
  apply Subtype.ext
  funext a
  rw [contract_eval,relations,action_eval,← dotProduct_mulVec]
  change _ ⬝ᵥ (grad a.x *ᵥ a.v 0) = 0
  rw [(mem_tangent a.x).mp (a.mem _),dotProduct_zero]

theorem jac_kills (h : Idx r → Z.tensors p) (hh : Z.contract p h = 0)
    (e : Z.Index ↪ Idx r) : (minorMatrix Z.jac e).det • h ∈ (Z.relations p).range := by
  let u := Z.action p (minorMatrix Z.jac e).adjugate (h ∘ e)
  refine ⟨u,?_⟩
  funext j
  apply Subtype.ext
  funext a
  have ha : ∀ v, grad a.x *ᵥ v = 0 → (fun j => (h j).val a) ⬝ᵥ v = 0 := by
    intro v hv
    let b := a.cons v hv
    have hc := Z.contract_eval h b
    rw [hh,show b.tail = a from Args.tail_cons _ _ _] at hc
    exact hc.symm
  have he := Z.action_eval Z.jac u a
  unfold u at he
  rw [Z.action_eval (minorMatrix Z.jac e).adjugate] at he
  have hm := (eval a.x.coord).map_adjugate (minorMatrix Z.jac e)
  change (minorMatrix Z.jac e).adjugate.map (eval a.x.coord) =
    (minorMatrix (grad a.x) e).adjugate at hm
  rw [hm] at he
  have hr := he.trans (annihilator (grad a.x) e ha)
  change (Z.action p Z.jac u j).val a =
    ((minorMatrix Z.jac e).det • (h j).val) a
  rw [smul_value,RingHom.map_det]
  exact congrFun hr j

end NcCubic.Paper.LowTwist.Variety
