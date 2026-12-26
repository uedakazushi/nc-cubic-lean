/- Pick a smooth nonzero point of the affine cone and a nonzero
maximal minor. A nonzero radial coordinate lies outside its columns,
and two further coordinates can be reserved for the nonzero bracket. -/
module

public import NcCubic.PaperVanishingMinor
public import NcCubic.PaperVanishingReduced
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial Matrix LowTwist LowTwist.Variety
attribute [local instance] MvPolynomial.gradedAlgebra

theorem extend_pair {I σ : Type} [Fintype I] [Fintype σ]
    (e : I ↪ σ) {a : σ} (ha : a ∉ Set.range e)
    (hc : Fintype.card I + 3 ≤ Fintype.card σ) :
    ∃ j : Fin 2 → σ, Function.Injective (Sum.elim e j) ∧ a ∉ Set.range (Sum.elim e j) := by
  classical
  let T := {l : σ // l ∉ Set.range e}
  let b : T := ⟨a,ha⟩
  have ht : Fintype.card T = Fintype.card σ - Fintype.card I := by
    unfold T
    rw [
      Fintype.card_subtype_compl (fun i => i ∈ Set.range e),
      Set.card_range_of_injective e.injective]
  have he : Fintype.card (Fin 2) ≤ Fintype.card {l : T // l ≠ b} := by
    rw [Fintype.card_subtype_compl (fun l => l = b),Fintype.card_fin,ht]
    simp
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le he
  let k : Fin 2 → σ := fun i => (j i).val.val
  have hk (i : Fin 2) : k i ∉ Set.range e := (j i).val.property
  refine ⟨k,?_,?_⟩
  · rintro (i|i) (l|l) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (hk l ⟨i,h⟩)
    · exact False.elim (hk i ⟨l,h.symm⟩)
    · exact congrArg Sum.inr (j.injective (Subtype.ext (Subtype.ext h)))
  · rintro ⟨i|i,hi⟩
    · exact ha ⟨i,hi⟩
    · exact (j i).property (Subtype.ext hi)

variable {r n : ℕ} (Z : Variety r n)

theorem hasPoint : Nonempty Z.Point := by
  by_contra h
  have he : (1 : S r) ∈ Z.ideal.toIdeal := Z.detect (fun x => False.elim (h ⟨x⟩))
  have ho : origin r ≤ RingHom.ker (eval (0 : Vec r)) := by
    rw [origin,Ideal.span_le,Set.range_subset_iff]
    intro j
    simp
  have hh := RingHom.mem_ker.mp (ho (Z.in_origin he))
  simp at hh

variable {Z} (x : Z.Point) (e : Z.Index ↪ Idx r)

theorem radial_outside (he : eval x.coord (minorMatrix Z.jac e).det ≠ 0) :
    ∃ a : Idx r, x.coord a ≠ 0 ∧ a ∉ Set.range e := by
  by_contra! hz
  have ht (j : Idx r) (hj : j ∉ Set.range e) : x.coord j = 0 := by
    by_contra h
    exact hj (hz j h)
  rw [RingHom.map_det] at he
  have hm : (x.coord ∘ e) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero he
    funext i
    exact (Fintype.sum_of_injective e e.injective _ (fun j => grad x i j * x.coord j)
      (fun j hj => by rw [ht j hj,mul_zero]) (fun _ => rfl)).trans
      (congrFun ((mem_tangent x).mp (radial x)) i)
  apply x.ne
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨l,rfl⟩ := hj
    exact congrFun hm l
  exact ht j hj

end NcCubic.Paper.CIJacobian
