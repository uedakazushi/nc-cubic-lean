/- Algebraic tests over a generic parameter field. -/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.Module.Torsion.Free

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B]

/-- If a system of equations admits no solution in a field where the base
injects, its ideal contains a nonzero parameter polynomial. -/
theorem eliminate (K : Type) [Field K] [Algebra K B] (u : A →+* B) (I : Ideal B)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (φ : B →ₐ[K] L),
      Function.Injective (φ.toRingHom.comp u) → I ≤ RingHom.ker φ → False) :
    ∃ a : A, a ≠ 0 ∧ u a ∈ I := by
  by_contra hn
  let S := (nonZeroDivisors A).map u
  have hd : Disjoint (I : Set B) S := by
    rw [Set.disjoint_left]
    rintro _ hI ⟨a,ha,rfl⟩
    exact hn ⟨a,mem_nonZeroDivisors_iff_ne_zero.mp ha,hI⟩
  obtain ⟨P,hP,hIP,hPS⟩ := I.exists_le_prime_disjoint S hd
  let L := FractionRing (B ⧸ P)
  let φ := (IsScalarTower.toAlgHom K (B ⧸ P) L).comp (Ideal.Quotient.mkₐ K P)
  have he (b : B) : φ b = 0 ↔ b ∈ P := by
    change algebraMap (B ⧸ P) L (Ideal.Quotient.mk P b) = 0 ↔ _
    rw [← map_zero (algebraMap (B ⧸ P) L), (IsFractionRing.injective _ _).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  refine h L φ ?_ (fun b hb => RingHom.mem_ker.mpr ((he b).mpr (hIP hb)))
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro a ha
  rw [Ideal.mem_bot]
  by_contra hnz
  exact Set.disjoint_left.mp hPS ((he _).mp (RingHom.mem_ker.mp ha))
    ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr hnz,rfl⟩

theorem regular_of_generic (K : Type) [Field K] [Algebra K B]
    (A : Type) [CommRing A] [IsDomain A] [Algebra A B] [Module.IsTorsionFree A B]
    (b : B) (h : ∀ (L : Type) [Field L] [Algebra K L] (φ : B →ₐ[K] L),
      Function.Injective (φ.toRingHom.comp (algebraMap A B)) → φ b ≠ 0) : IsRegular b := by
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro x hx
  let I := Submodule.colon (⊥ : Ideal B) (Ideal.span {x})
  have hb : b ∈ I := Ideal.mem_colon_span_singleton.mpr (by rw [Ideal.mem_bot,mul_comm,hx])
  obtain ⟨a,ha,hI⟩ := eliminate K (algebraMap A B) I fun L _ _ φ hi hI =>
    h L φ hi (RingHom.mem_ker.mp (hI hb))
  have he : a • x = 0 := by
    rw [Algebra.smul_def]
    exact Ideal.mem_bot.mp (Ideal.mem_colon_span_singleton.mp hI)
  exact (smul_eq_zero.mp he).resolve_left ha

end NcCubic.Paper.ResidualZero
