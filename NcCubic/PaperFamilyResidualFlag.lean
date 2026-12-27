/- A lower bound on the height of a regular fibre component. Free one
active coordinate in each block, one block at a time, over the residue
domain of a prime. The nonzero partials witness strictness of the flag. -/
module
public import NcCubic.PaperClosureFibre

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Closure
open scoped Classical
variable {σ : Type} (P : Ideal (RingOf σ))

def perturb (I : Set σ) : RingOf σ →+* MvPolynomial σ (RingOf σ ⧸ P) :=
  eval₂Hom (C.comp ((Ideal.Quotient.mk P).comp C))
    (fun i => C (Ideal.Quotient.mk P (X i)) + if i ∈ I then X i else 0)

@[simp] theorem perturb_C (I : Set σ) (a : ℂ) :
    perturb P I (C a) = C (Ideal.Quotient.mk P (C a)) := by simp [perturb]

@[simp] theorem perturb_X (I : Set σ) (i : σ) :
    perturb P I (X i) = C (Ideal.Quotient.mk P (X i)) + if i ∈ I then X i else 0 := by
  simp [perturb]

def node (I : Set σ) := RingHom.ker (perturb P I)

theorem node_prime [P.IsPrime] (I : Set σ) : (node P I).IsPrime := RingHom.ker_isPrime _

theorem node_empty : node P ∅ = P := by
  have he : perturb P ∅ = C.comp (Ideal.Quotient.mk P) := by ext <;> simp
  ext p
  rw [node,RingHom.mem_ker,he,RingHom.comp_apply,C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]

theorem node_anti {I J : Set σ} (h : I ⊆ J) : node P J ≤ node P I := by
  let φ := eval₂Hom (C : (RingOf σ ⧸ P) →+* MvPolynomial σ (RingOf σ ⧸ P))
    (fun i => if i ∈ I then X i else 0)
  have he : φ.comp (perturb P J) = perturb P I := by
    ext a
    · simp [φ]
    · by_cases hi : a ∈ I
      · simp [φ,hi,h hi]
      · by_cases hj : a ∈ J <;> simp [φ,hi,hj]
  intro p hp
  rw [node,RingHom.mem_ker] at hp ⊢
  rw [← he,RingHom.comp_apply,hp,map_zero]

theorem derivative_perturb {I : Set σ} {i : σ} (hi : i ∈ I) (p : RingOf σ) :
    pderiv i (perturb P I p) = perturb P I (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    have hX : pderiv i (perturb P I (X j)) = perturb P I (pderiv i (X j)) := by
      by_cases hj : j ∈ I
      · by_cases h : j = i <;> simp [hj,hi,pderiv_X,h]
      · simp [hj,pderiv_X_of_ne (ne_of_mem_of_not_mem hi hj).symm]
    rw [map_mul,pderiv_mul,hp,hX,pderiv_mul,map_add,map_mul,map_mul]

theorem node_strict {I J : Set σ} (h : I ⊆ J) {p : RingOf σ} (hp : p ∈ node P I)
    {i : σ} (hi : i ∈ J) (hd : pderiv i p ∉ P) : node P J < node P I := by
  apply lt_of_le_not_ge (node_anti P h)
  intro he
  apply hd
  rw [← node_empty P]
  apply node_anti P (Set.empty_subset J)
  change perturb P J (pderiv i p) = 0
  rw [← derivative_perturb P hi,show perturb P J p = 0 from he hp,map_zero]

/-- Independent shifts are indexed by the blocks, one per nonzero
direction of the gradient. The equations need not be irreducible. -/
theorem flag_bound [P.IsPrime] {ι : Type} [Fintype ι] (a : ι → σ)
    (p : ι → RingOf σ) (hd : ∀ i, pderiv (a i) (p i) ∉ P)
    (hfix : ∀ I : Finset ι, ∀ i ∉ I, p i ∈ node P (a '' (I : Set ι))) :
    (Fintype.card ι : ℕ∞) ≤ P.height := by
  have hb (I : Finset ι) : (node P (a '' (I : Set ι))).height + I.card ≤ P.height := by
    induction I using Finset.induction_on with
    | empty => simp [node_empty]
    | @insert i I hi ih =>
      have h : node P (a '' (↑(insert i I) : Set ι)) < node P (a '' (I : Set ι)) :=
        node_strict P (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) (hfix I i hi)
          (Set.mem_image_of_mem _ (Finset.mem_insert_self _ _)) (hd i)
      have := node_prime P (a '' (I : Set ι))
      have := node_prime P (a '' (↑(insert i I) : Set ι))
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_comm _ (1 : ℕ∞),← add_assoc]
      exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime h) _).trans ih
  simpa using (le_add_self.trans (hb Finset.univ))

end NcCubic.Paper.Residual
