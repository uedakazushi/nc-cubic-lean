/- Lifting homogeneous generators over the polynomial parameter ring. -/
module
public import NcCubic.PaperCoverLift

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K τ E S : Type*} [Field K] [CommRing S] [Fintype E]

def Spanned (φ : MvPolynomial τ K →+* S) (b : E → S) (I : Ideal S) (p : S) : Prop :=
  ∃ c, p - combination φ b c ∈ I

variable {φ : MvPolynomial τ K →+* S} {b : E → S} {I : Ideal S} {p q : S}

theorem Spanned.of_mem (h : p ∈ I) : Spanned φ b I p := by
  exact ⟨0, by simpa [combination] using h⟩

theorem Spanned.zero : Spanned φ b I 0 := Spanned.of_mem (Ideal.zero_mem _)

theorem Spanned.add (hp : Spanned φ b I p) (hq : Spanned φ b I q) :
    Spanned φ b I (p+q) := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hq
  refine ⟨c+d, ?_⟩
  have he : combination φ b (c+d) = combination φ b c + combination φ b d := by
    simp [combination, add_mul, Finset.sum_add_distrib]
  rw [he, add_sub_add_comm]
  exact Ideal.add_mem _ hc hd

theorem Spanned.sum {α : Type*} (s : Finset α) (f : α → S)
    (h : ∀ i, Spanned φ b I (f i)) : Spanned φ b I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Spanned.zero (φ := φ) (b := b) (I := I))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Spanned.mul (hp : Spanned φ b I p) (a : MvPolynomial τ K) :
    Spanned φ b I (φ a * p) := by
  obtain ⟨c,hc⟩ := hp
  exact ⟨fun e => a * c e, by
    rw [combination_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hc⟩

theorem Spanned.generator (e : E) (a : MvPolynomial τ K) : Spanned φ b I (φ a * b e) := by
  classical
  refine ⟨Pi.single e a, ?_⟩
  simp [combination, Pi.single_apply, apply_ite φ, ite_mul]

section polynomial
variable {σ : Type*} [Fintype τ]
  (u : τ → σ) (b : E → MvPolynomial σ K) (I : Ideal (MvPolynomial σ K))

/-- A homogeneous spanning family after setting all parameters to zero already
generates over the parameter ring. No finiteness assumption on the target. -/
theorem generate (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hb : ∀ e, ∃ d, (b e).IsHomogeneous d)
    (h : ∀ p, ∃ c : E → K, p - ∑ e, C (c e) * b e ∈
      I ⊔ Ideal.span (Set.range (fun i => X (u i)))) (p : MvPolynomial σ K) :
    Spanned (rename u).toRingHom b I p := by
  let φ := (rename u (R := K)).toRingHom
  have step (d : ℕ) (p : MvPolynomial σ K) (hp : p.IsHomogeneous d) : Spanned φ b I p := by
    induction d using Nat.strong_induction_on generalizing p with
    | h d ih =>
      obtain ⟨c,hc⟩ := h p
      obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hc
      obtain ⟨w,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
      have he' := congrArg (homogeneousComponent d) (eq_sub_iff_add_eq.mp he)
      rw [map_add, map_add, map_sum, map_sum, homogeneousComponent_eq_self hp] at he'
      rw [← he']
      refine ((Spanned.of_mem (homogeneousComponent_mem_of_mem hI hy d)).add ?_).add ?_
      · apply Spanned.sum
        intro i
        cases d with
        | zero =>
          have hm : homogeneousComponent 0 (w i * X (u i)) = 0 := by
            rw [← decomposition.decompose'_apply]
            exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule σ K)
              ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _)) (by decide : ¬ 1 ≤ 0)
          rw [hm]
          exact Spanned.zero
        | succ d =>
          have hm : homogeneousComponent (d+1) (w i * X (u i)) =
              homogeneousComponent d (w i) * X (u i) := by
            rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
            exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule σ K) (i := d)
              (a := w i) ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _))
          rw [hm, mul_comm]
          have hh := ih d (Nat.lt_succ_self d) _ (homogeneousComponent_isHomogeneous d (w i))
          simpa [φ] using hh.mul (X i)
      · apply Spanned.sum
        intro e
        obtain ⟨n,hn⟩ := hb e
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule n _).mpr (hn.C_mul (c e)))]
        split
        · simpa [φ] using Spanned.generator (φ := φ) (b := b) (I := I) e (C (c e))
        · exact Spanned.zero
  rw [← sum_homogeneousComponent p]
  exact Spanned.sum _ _ fun d => step d _ (homogeneousComponent_isHomogeneous d p)

end polynomial
end NcCubic.Paper.CriticalCover
