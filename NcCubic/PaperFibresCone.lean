/- Rank and vertical tangent spaces for the polynomial map of cones.
Regularity is detected by the k separate, nonzero gradients. -/
module
public import NcCubic.PaperFibresBase
public import NcCubic.PaperLogAdjunction

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial Matrix Module
variable {k m K M : ℕ}

def dvalues (p : Base k m → Poly K M) (x : Space K M) : Space K M →ₗ[ℂ] Values k m :=
  LinearMap.pi (fun i => differential (p i) x)

theorem dvalues_apply (p : Base k m → Poly K M) (x v : Space K M) (i : Base k m) :
    dvalues p x v i = differential (p i) x v := rfl

theorem dvalues_center (f : Potentials k m) (x v : Space k m) (i : Fin m) :
    dvalues (system f) x v (.inl i) = v (.inr i) := differential_X _ _ _

theorem dvalues_active {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (x v : Space k m) (s : Fin k) :
    dvalues (system f) x v (.inr s) =
      grad F x s ⬝ᵥ block v s + ∑ i, centralJacobian f x s i * v (.inr i) :=
  differential_part hsum x v s

theorem sumActive_dvalues {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (x v : Space k m) :
    sumActive (dvalues (system f) x v) = differential F x v := by
  simp only [sumActive,dvalues_apply,system,Sum.elim_inr,hsum,differential_apply,map_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem truncated_dvalues (f : Potentials (k+1) m) (x v : Space (k+1) m) :
    forgetLast (dvalues (system f) x v) = dvalues (truncated f) x v := by
  ext i
  simp [forgetLast,dvalues_apply,truncated_eq]

/-- Solve for one component in each block, after choosing all passive
components. This gives independent differentials everywhere on this open. -/
theorem dvalues_surjective {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (x : Space k m) (h : ∀ s, grad F x s ≠ 0) :
    Function.Surjective (dvalues (system f) x) := by
  intro z
  have hex (s : Fin k) : ∃ u : Triple, grad F x s ⬝ᵥ u =
      z (.inr s) - ∑ i, centralJacobian f x s i * z (.inl i) := by
    have hn : form (grad F x s) ≠ 0 := (dotProductEquiv ℂ _).map_ne_zero_iff.mpr (h s)
    exact LinearMap.surjective hn _
  choose u hu using hex
  let v : Space k m := Sum.elim (fun p => u p.1 p.2) (fun i => z (.inl i))
  refine ⟨v,?_⟩
  funext j
  cases j with
  | inl i => exact dvalues_center f x v i
  | inr s =>
    rw [dvalues_active hsum,show block v s = u s from rfl,hu]
    exact sub_add_cancel _ _

/-- The restricted derivative surjects onto the degrees of freedom that
remain after setting the sum of the cubic coordinates to zero. -/
theorem truncated_surjective {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (x : Space (k+1) m) (h : ∀ s, grad F x s ≠ 0) :
    ∀ z, ∃ v, differential F x v = 0 ∧ dvalues (truncated f) x v = z := by
  intro z
  obtain ⟨v,hv⟩ := dvalues_surjective hsum x h (complete z)
  exact ⟨v,by rw [← sumActive_dvalues hsum,hv,sumActive_complete],
    by rw [← truncated_dvalues,hv,forgetLast_complete]⟩

theorem dvalues_zero_iff {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x v : Space k m) :
    dvalues (system f) x v = 0 ↔
      (∀ i, v (.inr i) = 0) ∧ ∀ s, grad F x s ⬝ᵥ block v s = 0 := by
  constructor
  · intro hv
    have hc (i : Fin m) : v (.inr i) = 0 := (dvalues_center f x v i).symm.trans
      (congrFun hv (.inl i))
    exact ⟨hc,fun s => by simpa [dvalues_active hsum,hc] using congrFun hv (.inr s)⟩
  · rintro ⟨hc,hg⟩
    funext i
    cases i <;> simp [dvalues_center,dvalues_active hsum,hc,hg]

theorem sharp_le_ker {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) :
    (sharp m (grad F x)).range ≤ (dvalues (system f) x).ker := by
  intro v hv
  obtain ⟨hc,hg⟩ := (mem_sharp_range _ _).mp hv
  refine (dvalues_zero_iff hsum x v).mpr ⟨hc,fun s => ?_⟩
  by_cases hs : grad F x s = 0
  · simp [hs]
  · simpa [hs] using hg s

theorem sharp_eq_ker {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (h : ∀ s, grad F x s ≠ 0) :
    (sharp m (grad F x)).range = (dvalues (system f) x).ker := by
  refine le_antisymm (sharp_le_ker hsum x) ?_
  intro v hv
  obtain ⟨hc,hg⟩ := (dvalues_zero_iff hsum x v).mp hv
  exact (mem_sharp_range _ _).mpr ⟨hc,fun s => by simpa [h s] using hg s⟩

/-- At full block rank the Euler line lies in the image precisely at
base points. No assumption on the central plane cubic restrictions enters. -/
theorem radial_iff_base {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (x : Space k m) (h : ∀ s, grad F x s ≠ 0) :
    x ∈ (sharp m (grad F x)).range ↔ values (system f) x = 0 := by
  rw [sharp_eq_ker hsum x h,LinearMap.mem_ker,funext_iff,funext_iff]
  apply forall_congr'
  intro i
  rw [dvalues_apply,differential_euler (weight_system hf i)]
  cases i <;> simp [weight,values]

end NcCubic.Paper.Fibres
