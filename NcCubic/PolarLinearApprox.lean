/- A closed-image lemma for finite systems over a noetherian local
ring. The solutions at finite order need not be compatible. -/
module
public import Mathlib.RingTheory.Filtration

@[expose] public section
namespace NcCubic.Paper.Moving.FiniteSystem
open IsLocalRing

variable {A ι : Type} [CommRing A] [Fintype ι]

theorem entries (I : Ideal A) (x : ι → A) (hx : ∀ i, x i ∈ I) :
    x ∈ I • (⊤ : Submodule A (ι → A)) := by
  classical
  have he : (∑ i, x i • (Pi.single i (1 : A) : ι → A)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- Solve the homogeneous system with an extra prescribed class
modulo any submodule of the domain. The proof passes to a quotient of
a finite free module and applies Krull intersection there. -/
theorem approximate [IsLocalRing A] [IsNoetherianRing A]
    {V : Type} [AddCommGroup V] [Module A V] (L : V →ₗ[A] (ι → A))
    (S : Submodule A V) (x : V)
    (h : ∀ r : ℕ, 1 ≤ r → ∃ y : V, x - y ∈ S ∧ ∀ i, L y i ∈ (maximalIdeal A)^r) :
    ∃ y : V, x - y ∈ S ∧ L y = 0 := by
  let K := S.map L
  have hq : K.mkQ (L x) ∈ ⨅ r : ℕ, (maximalIdeal A)^r •
      (⊤ : Submodule A ((ι → A) ⧸ K)) := by
    rw [Submodule.mem_iInf]
    rintro (_ | r)
    · simp
    obtain ⟨y,hy,he⟩ := h (r+1) (Nat.succ_pos _)
    have hk : L x - L y ∈ K := ⟨x-y,hy,map_sub L x y⟩
    have heq : K.mkQ (L x) = K.mkQ (L y) := (Submodule.Quotient.eq K).mpr hk
    have ht : K.mkQ (L y) ∈ ((maximalIdeal A)^(r+1) •
        (⊤ : Submodule A (ι → A))).map K.mkQ := ⟨L y,entries _ _ he,rfl⟩
    rw [Submodule.map_smul''] at ht
    rw [heq]
    simpa only [Submodule.map_top,Submodule.range_mkQ] using ht
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',Submodule.mem_bot] at hq
  obtain ⟨z,hz,he⟩ := (Submodule.Quotient.mk_eq_zero K).mp hq
  refine ⟨x-z,by simpa using hz,?_⟩
  rw [map_sub,he,sub_self]

end NcCubic.Paper.Moving.FiniteSystem
