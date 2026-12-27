/- The closed embedding of the weighted base for X in the ambient
base, including the kernel of the map on homogeneous coordinates. -/
module
public import NcCubic.PaperFibresProjMap
public import NcCubic.PaperFibresBase
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {k m r s : ℕ}

abbrev Coord (k m : ℕ) := MvPolynomial (Base k m) ℂ

theorem substitute_weighted (p : Base k m → Coord r s)
    (hp : ∀ i, (p i).IsWeightedHomogeneous weight (weight i))
    {d : ℕ} {g : Coord k m} (hg : g.IsWeightedHomogeneous weight d) :
    (aeval p g).IsWeightedHomogeneous weight d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact (grading r s d).zero_mem
  | add f g hf hg ih jh =>
    rw [map_add]
    exact ih.add jh
  | monomial b a ha =>
    rw [aeval_monomial,← ha,Finsupp.weight_apply]
    exact (IsWeightedHomogeneous.prod b.support (fun i => p i ^ b i)
      (fun i => b i • weight i) (fun i _ => (hp i).pow _)).C_mul _

def equation (k m : ℕ) : Coord k m := ∑ t : Fin k, X (.inr t)
theorem equation_degree (k m : ℕ) : (equation k m).IsWeightedHomogeneous weight 3 :=
  IsWeightedHomogeneous.sum (w := weight) Finset.univ (fun t : Fin k => (X (.inr t) : Coord k m))
    3 (fun t _ => isWeightedHomogeneous_X ℂ (weight (k := k) (m := m)) (.inr t))

def omitLast (k m : ℕ) : Base k m → Base (k+1) m := fun i => lastBlock k m (.inl i)
def inputs (k m : ℕ) : Base (k+1) m → Coord k m :=
  Sum.elim X (fun _ => -equation k m) ∘ (lastBlock k m).symm

theorem input_old (i : Base k m) : inputs k m (omitLast k m i) = X i := by
  simp [inputs,omitLast]

theorem input_last (k m : ℕ) : inputs k m (.inr (Fin.last k)) = -equation k m := by
  rw [← lastBlock_last,inputs,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem inputs_degree (i : Base (k+1) m) :
    (inputs k m i).IsWeightedHomogeneous weight (weight i) := by
  obtain ⟨j,rfl⟩ := (lastBlock k m).surjective i
  rcases j with j|⟨⟩
  · rw [show lastBlock k m (.inl j) = omitLast k m j from rfl,input_old]
    have he : weight (omitLast k m j) = weight j := by cases j <;> simp [omitLast,weight]
    rw [he]
    exact isWeightedHomogeneous_X _ _ _
  · rw [lastBlock_last,input_last]
    exact (equation_degree k m).neg

def restriction (k m : ℕ) : Coord (k+1) m →ₐ[ℂ] Coord k m := aeval (inputs k m)
def gradedRestriction (k m : ℕ) : grading (k+1) m →+*ᵍ grading k m :=
  ⟨(restriction k m).toRingHom,fun {_ _} h => substitute_weighted _ inputs_degree h⟩

theorem onto (k m : ℕ) : Function.Surjective (gradedRestriction k m) := by
  have he : (restriction k m).comp (rename (omitLast k m)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,rename_X,restriction,aeval_X,input_old,AlgHom.id_apply]
  intro p
  exact ⟨_,DFunLike.congr_fun he p⟩

theorem equation_split (k m : ℕ) :
    equation (k+1) m = rename (omitLast k m) (equation k m) + X (.inr (Fin.last k)) := by
  rw [equation,Fin.sum_univ_castSucc]
  simp [equation,map_sum,omitLast]

theorem restriction_zero (k m : ℕ) : restriction k m (equation (k+1) m) = 0 := by
  rw [equation_split,restriction,map_add,aeval_X,input_last]
  have e : aeval (inputs k m) (rename (omitLast k m) (equation k m)) = equation k m := by
    rw [equation,map_sum,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [rename_X,aeval_X,input_old]
  rw [e,add_neg_cancel]

theorem restriction_ker (k m : ℕ) :
    RingHom.ker (restriction k m) = Ideal.span {equation (k+1) m} := by
  let Q := Ideal.Quotient.mkₐ ℂ (Ideal.span {equation (k+1) m})
  have he : Q.comp ((rename (omitLast k m)).comp (restriction k m)) = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨j,rfl⟩ := (lastBlock k m).surjective i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,restriction,aeval_X]
    rcases j with j|⟨⟩
    · rw [show lastBlock k m (.inl j) = omitLast k m j from rfl,input_old,rename_X]
    · rw [lastBlock_last,input_last,map_neg,map_neg,neg_eq_iff_add_eq_zero,← map_add,
        ← equation_split]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker] at hg
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q g = 0
    rw [← DFunLike.congr_fun he g,AlgHom.comp_apply,AlgHom.comp_apply,hg,map_zero,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact restriction_zero k m

def inclusion (k m : ℕ) : scheme k m ⟶ scheme (k+1) m :=
  Proj.map (gradedRestriction k m) (Proj.irrelevant_le_map_of_surjective _ (onto k m))

instance inclusion_closed (k m : ℕ) : IsClosedImmersion (inclusion k m) :=
  Proj.isClosedImmersion_map_of_surjective' _ (onto k m)

theorem inclusion_apply (x : Values k m) (hx : x ≠ 0) :
    inclusion k m (ofTuple x hx) = ofTuple (complete x) (complete_ne_zero hx) := by
  have he : (aeval x).comp (restriction k m) = aeval (complete x) := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨j,rfl⟩ := (lastBlock k m).surjective i
    rw [AlgHom.comp_apply,restriction,aeval_X,aeval_X]
    rcases j with j|⟨⟩
    · rw [complete_inl,show lastBlock k m (.inl j) = omitLast k m j from rfl,input_old,aeval_X]
    · rw [lastBlock_last,complete_last,input_last,equation,map_neg,map_sum]
      simp only [aeval_X,sumActive]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d g hg
  change restriction k m g ∈ (ofTuple x hx).asHomogeneousIdeal ↔ _
  have hg' : restriction k m g ∈ grading k m d := substitute_weighted _ inputs_degree hg
  rw [mem_tuple hg',mem_tuple hg]
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using
    iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he g))

theorem inclusion_realizes (z : WeightedSpace k m) :
    inclusion k m (closedEquiv k m z).val = (closedEquiv (k+1) m (embedBase k m z)).val := by
  induction z using point_induction with
  | h x hx => exact inclusion_apply x hx

end NcCubic.Paper.Fibres.Weighted
