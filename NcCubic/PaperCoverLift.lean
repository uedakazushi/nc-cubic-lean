/- Lifting independent special-fiber classes along a regular system of parameters. -/
module

public import NcCubic.PaperCoverRegular
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K τ E S : Type*} [Field K] [CommRing S] [Fintype E]

theorem mem_vars_of_constant_zero {p : MvPolynomial τ K} (hp : constantCoeff p = 0) :
    p ∈ idealOfVars τ K := by
  rw [← pow_one (idealOfVars τ K), mem_pow_idealOfVars_iff']
  intro d hd
  have hz := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
  rw [hz, ← constantCoeff_eq]
  exact hp

/-- Separation in the variable Xᵢ for any homogeneous ideal. -/
theorem mem_of_all_powers {J : Ideal (MvPolynomial τ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule τ K)) (i : τ) (p : MvPolynomial τ K)
    (hp : ∀ n : ℕ, p ∈ J ⊔ Ideal.span {X i ^ n}) : p ∈ J := by
  apply (mem_iff_homogeneousComponent_mem hJ _).mpr
  intro d
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (hp (d+1))
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hm : homogeneousComponent d ((X i : MvPolynomial τ K) ^ (d+1) * w) = 0 := by
    rw [mul_comm, ← decomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule τ K)
      ((mem_homogeneousSubmodule (d+1) _).mpr (isHomogeneous_X_pow _ _))
      (Nat.lt_succ_self d).not_ge
  rw [← he, map_add, hm, add_zero]
  exact homogeneousComponent_mem_of_mem hJ hy d

variable (φ : MvPolynomial τ K →+* S) (b : E → S)

/-- Linear combination with polynomial coefficients in the parameters. -/
def combination (c : E → MvPolynomial τ K) : S := ∑ e, φ (c e) * b e

theorem combination_sub (c d : E → MvPolynomial τ K) :
    combination φ b (fun e => c e - d e) = combination φ b c - combination φ b d := by
  simp [combination, sub_mul, Finset.sum_sub_distrib]

theorem combination_mul (a : MvPolynomial τ K) (c : E → MvPolynomial τ K) :
    combination φ b (fun e => a * c e) = φ a * combination φ b c := by
  simp [combination, Finset.mul_sum, mul_assoc]

theorem combination_mem {J : Ideal (MvPolynomial τ K)} {I : Ideal S}
    (h : J.map φ ≤ I) (c : E → MvPolynomial τ K) (hc : ∀ e, c e ∈ J) :
    combination φ b c ∈ I :=
  Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (h (Ideal.mem_map_of_mem _ (hc e)))

theorem split_off_parameter {J : Ideal (MvPolynomial τ K)} {I : Ideal S}
    (h : J.map φ ≤ I) (i : τ)
    (hr : ∀ y, φ (X i) * y ∈ I → y ∈ I)
    (c : E → MvPolynomial τ K) (hc : combination φ b c ∈ I)
    (hd : ∀ e, c e ∈ J ⊔ Ideal.span {X i}) :
    ∃ d : E → MvPolynomial τ K, combination φ b d ∈ I ∧ ∀ e, c e - X i * d e ∈ J := by
  have hd' (e : E) : ∃ a, c e - X i * a ∈ J := by
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp (hd e)
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hq
    exact ⟨a, by rw [← he, add_sub_cancel_right]; exact hp⟩
  choose d hd using hd'
  refine ⟨d, hr _ ?_, hd⟩
  have hm := combination_mem φ b h (fun e => c e - X i * d e) hd
  rw [combination_sub, combination_mul] at hm
  simpa only [sub_sub_cancel] using Ideal.sub_mem _ hc hm

/-- Cancel a regular parameter repeatedly; every coefficient lies in J modulo
every power of that parameter, so lies in J. -/
theorem independent_step {J : Ideal (MvPolynomial τ K)} {I : Ideal S}
    (hJ : J.IsHomogeneous (homogeneousSubmodule τ K)) (h : J.map φ ≤ I) (i : τ)
    (hr : ∀ y, φ (X i) * y ∈ I → y ∈ I)
    (hnext : ∀ c, combination φ b c ∈ I ⊔ Ideal.span {φ (X i)} →
      ∀ e, c e ∈ J ⊔ Ideal.span {X i}) :
    ∀ c, combination φ b c ∈ I → ∀ e, c e ∈ J := by
  have hall (n : ℕ) : ∀ c, combination φ b c ∈ I → ∀ e, c e ∈ J ⊔ Ideal.span {X i ^ n} := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro c hc e
      obtain ⟨d,hd,hcd⟩ := split_off_parameter φ b h i hr c hc
        (hnext c (Ideal.mem_sup_left hc))
      obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp (ih d hd e)
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hq
      have hm : X i * d e ∈ J ⊔ Ideal.span {X i ^ (n+1)} := by
        rw [← he, mul_add, ← mul_assoc, ← pow_succ']
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hp))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
      simpa only [sub_add_cancel] using Ideal.add_mem _ (Ideal.mem_sup_left (hcd e)) hm
  exact fun c hc e => mem_of_all_powers hJ i _ fun n => hall n c hc e

/-- Independence of the lifts over the polynomial parameter ring. -/
theorem independent_aux (l : List τ) (rs : List S) (J : Ideal (MvPolynomial τ K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule τ K))
    (hmap : J.map φ ≤ Ideal.ofList rs)
    (hfull : J ⊔ Ideal.ofList (l.map X) = idealOfVars τ K)
    (hr : IsWeaklyRegular S (rs ++ l.map (fun i => φ (X i))))
    (hb : ∀ c : E → K, combination φ b (fun e => C (c e)) ∈
      Ideal.ofList (rs ++ l.map (fun i => φ (X i))) → c = 0) :
    ∀ c, combination φ b c ∈ Ideal.ofList rs → ∀ e, c e ∈ J := by
  induction l generalizing rs J with
  | nil =>
    simp only [List.map_nil, Ideal.ofList_nil, sup_bot_eq] at hfull
    subst J
    simp only [List.map_nil, List.append_nil] at hb
    intro c hc e
    let a := fun e => constantCoeff (c e)
    have hm := combination_mem φ b hmap (fun e => c e - C (a e)) (fun e =>
      mem_vars_of_constant_zero (by simp [a]))
    rw [combination_sub] at hm
    have hz := hb a (by simpa only [sub_sub_cancel] using Ideal.sub_mem _ hc hm)
    exact mem_vars_of_constant_zero (congrFun hz e)
  | cons i l ih =>
    simp only [List.map_cons] at hr hb hfull
    apply independent_step φ b hJ hmap i (regular_step hr)
    have hh : (J ⊔ Ideal.span {X i}).IsHomogeneous (homogeneousSubmodule τ K) := by
      refine hJ.sup (Ideal.homogeneous_span _ _ ?_)
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨1, isHomogeneous_X _ _⟩
    have hm : (J ⊔ Ideal.span {X i}).map φ ≤ Ideal.ofList (rs ++ [φ (X i)]) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.ofList_append,
        Ideal.ofList_singleton]
      exact sup_le_sup hmap le_rfl
    have hf : (J ⊔ Ideal.span {X i}) ⊔ Ideal.ofList (l.map X) = idealOfVars τ K := by
      rwa [Ideal.ofList_cons, ← sup_assoc] at hfull
    have hh' := ih (rs ++ [φ (X i)]) _ hh hm hf
      (by simpa using hr) (by simpa using hb)
    rwa [Ideal.ofList_append, Ideal.ofList_singleton] at hh'

theorem independent (l : List τ) (hl : ∀ i, i ∈ l) (rs : List S)
    (hr : IsWeaklyRegular S (rs ++ l.map (fun i => φ (X i))))
    (hb : ∀ c : E → K, combination φ b (fun e => C (c e)) ∈
      Ideal.ofList (rs ++ l.map (fun i => φ (X i))) → c = 0)
    (c : E → MvPolynomial τ K) (hc : combination φ b c ∈ Ideal.ofList rs) : c = 0 := by
  have hf : (⊥ : Ideal (MvPolynomial τ K)) ⊔ Ideal.ofList (l.map X) = idealOfVars τ K := by
    rw [bot_sup_eq, Ideal.ofList, idealOfVars]
    congr 1
    ext x
    simp [List.mem_map, Set.mem_range, hl]
  funext e
  exact (independent_aux φ b l rs ⊥ (Ideal.IsHomogeneous.bot _)
    (by rw [Ideal.map_bot]; exact bot_le) hf hr hb c hc e : c e ∈ (⊥ : Ideal _))

end NcCubic.Paper.CriticalCover
