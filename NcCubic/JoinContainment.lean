/- Scheme-theoretic containment of every selected join in the rank locus. -/
module
public import NcCubic.JoinSystem
public import NcCubic.PaperIdeal

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial BlockRank Paper.PlaneGradient
open Degeneracy (coords values radial partials conditions equations equations_le)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {S : Finset (Fin k)} {F : Poly k m} {f : Potentials k m}
  {p : Fin k → Ternary}
abbrev planes (f : Potentials k m) (s : Fin k) := restrict (f s)

theorem planes_degree (hf : ∀ s, (f s).IsHomogeneous 3) (s : Fin k) :
    (planes f s).IsHomogeneous 3 := by
  have hg (a : Fin 3 ⊕ Fin m) :
      ((Sum.elim X 0 : Fin 3 ⊕ Fin m → Ternary) a).IsHomogeneous 1 := by
    rcases a with i|i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ 1
  exact (hf s).aeval _ hg

theorem curves (hf : ∀ s, (f s).IsHomogeneous 3) :
    ∃ p : Fin k → Ternary, ∀ s, Curve (planes f s) (p s) :=
  Classical.axiomOfChoice fun s => curve_exists _ (planes_degree hf s)

theorem origin_zero {σ : Type} {g : MvPolynomial σ ℂ} {d : ℕ} (hd : 0 < d)
    (hg : g.IsHomogeneous d) : aeval (0 : σ → ℂ) g = 0 := by
  have hz : g.coeff 0 = 0 := hg.coeff_eq_zero (by simpa using hd.ne)
  simpa [aeval_zero,constantCoeff] using hz

variable {x : BlockIndex k m → ℂ}

theorem plane_eval (g : MvPolynomial (Fin 3 ⊕ Fin m) ℂ) (s : Fin k)
    (hz : ∀ a, x (.inr a) = 0) :
    aeval x (rename (blockVariable s) g) = aeval (x ∘ slot s) (restrict g) := by
  rw [aeval_rename, restrict, aeval_eq_bind₁ (Sum.elim X 0), aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp [blockVariable,slot,hz]

theorem part_zero (hf : ∀ s, (f s).IsHomogeneous 3)
    (hc : ∀ s, Curve (planes f s) (p s)) (hx : Product S m p x) (s : Fin k) :
    aeval x (part f s) = 0 := by
  rw [part, plane_eval _ _ hx.2.2]
  by_cases hs : s ∈ S
  · obtain ⟨r,hr⟩ := (hc s).divides
    change aeval _ (planes f s) = 0
    rw [hr, map_mul, hx.1 s hs, zero_mul]
  · have he : x ∘ slot s = 0 := funext fun i => hx.2.1 s hs i
    rw [he]
    exact origin_zero (by decide : 0 < 3) (planes_degree hf s)

theorem unused_gradient (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) (hx : Product S m p x) (s : Fin k) (hs : s ∉ S) (i : Fin 3) :
    values (eval x) F s i = 0 := by
  change aeval x (partials F s i) = 0
  rw [Degeneracy.partials_eq hsum, part]
  change aeval x (pderiv (blockVariable s (.inl i)) (rename (blockVariable s) (f s))) = 0
  rw [pderiv_rename (PolynomialBlocks.blockVariable_injective s), aeval_rename]
  have he : x ∘ blockVariable s = 0 := by
    funext a
    rcases a with i|a
    · exact hx.2.1 s hs i
    · exact hx.2.2 a
  rw [he]
  exact origin_zero (by decide : 0 < 2) (hf s).pderiv

theorem radial_zero (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ t, part f t)
    (hc : ∀ s, Curve (planes f s) (p s)) (hx : Product S m p x) (s : Fin k) :
    radial (values (eval x) F) (coords (eval x)) s = 0 := by
  have hh : eval x (part f s) = 0 := part_zero hf hc hx s
  rw [← Degeneracy.map_radial, Degeneracy.radial_euler hf hsum]
  simp only [map_sub, map_mul, hh, map_sum, eval_X, hx.2.2, mul_zero, zero_mul, Finset.sum_const_zero,
    sub_zero]


variable {j : ℕ}

/-- The only possible product of j+1 nonzero factors uses the whole
selected set. The remaining linear coordinates then vanish. -/
theorem vanish (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ t, part f t)
    (hc : ∀ s, Curve (planes f s) (p s)) (hx : Product S m p x) (hj : S.card = j+1) :
    Ideal.span {F} ⊔ equations F (j+1) ≤ RingHom.ker (eval x) := by
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, equations_le,
    Degeneracy.conditions_succ]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hsum,map_sum]
    exact Finset.sum_eq_zero fun s _ => part_zero hf hc hx s
  · intro a
    simp only [coords,eval_X,hx.2.2,Degeneracy.factors_trivial]
  · intro s i I hI hcard u
    by_cases h : I ⊆ S
    · have he := Finset.eq_of_subset_of_card_le h (hcard.symm ▸ hj.le)
      have hs : s ∉ S := fun hs => Finset.notMem_erase s _ (hI (he.symm ▸ hs))
      simp only [coords,eval_X,hx.2.1 s hs,zero_mul]
    · obtain ⟨t,ht,hne⟩ := Finset.not_subset.mp h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ht (unused_gradient hf hsum hx t hne _))
  · intro s _
    rw [radial_zero hf hsum hc hx]
    exact Degeneracy.factors_trivial _ _ _

theorem contained (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ t, part f t)
    (hc : ∀ s, Curve (planes f s) (p s)) (hj : S.card = j+1) :
    Ideal.span {F} ⊔ equations F (j+1) ≤ (joinIdeal S m hc).toIdeal := by
  rw [joinIdeal_eq]
  intro r hr
  rw [mem_vanishingIdeal_iff]
  intro x hx
  exact RingHom.mem_ker.mp (vanish hf hsum hc hx hj hr)

end NcCubic.Join
