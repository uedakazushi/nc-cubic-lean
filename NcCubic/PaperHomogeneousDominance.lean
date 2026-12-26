/- Algebraic detection of dominance. Finitely many affine orbit charts
covering all closed points of an integral affine variety include one
with injective pullback, and this persists on a suitable component. -/
module
public import NcCubic.PaperHomogeneousSpread
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
  [CommRing B] [Algebra ℂ B]

theorem separates [Algebra.FiniteType ℂ A] {a : A} (ha : a ≠ 0) :
    ∃ e : A →ₐ[ℂ] ℂ, e a ≠ 0 := by
  have : IsDomain (Localization.Away a) := Localization.Away.isDomain ha
  have : Algebra.FiniteType ℂ (Localization.Away a) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨e⟩ := specialize (Localization.Away a)
  refine ⟨e.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)),?_⟩
  exact (IsUnit.map e (IsLocalization.Away.algebraMap_isUnit a)).ne_zero

theorem field_rep (v : A →ₐ[ℂ] B) (h : Function.Injective v) :
    ∃ (K : Type) (_k : Field K) (_a : Algebra ℂ K) (e : B →ₐ[ℂ] K),
      Function.Injective (e.comp v) := by
  have hz : (⊥ : Ideal B).comap v ≤ (⊥ : Ideal A) := by
    intro a ha
    exact Ideal.mem_bot.mpr (h ((Ideal.mem_bot.mp ha).trans (map_zero v).symm))
  obtain ⟨q,-,hq,hq'⟩ := Ideal.exists_ideal_comap_le_prime ⊥ ⊥ hz
  let K := FractionRing (B ⧸ q)
  let j := IsScalarTower.toAlgHom ℂ (B ⧸ q) K
  let e := j.comp (Ideal.Quotient.mkₐ ℂ q)
  refine ⟨K,inferInstance,inferInstance,e,?_⟩
  intro a b hab
  have he : Ideal.Quotient.mk q (v a) = Ideal.Quotient.mk q (v b) :=
    IsFractionRing.injective (B ⧸ q) K hab
  have hm : v (a-b) ∈ q := by rw [map_sub]; exact Ideal.Quotient.eq.mp he
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (hq' hm))

omit [Algebra ℂ A] in
theorem dominant {ι : Type*} (s : Finset ι) (B : ι → Type) [∀ i, CommRing (B i)]
    (v : ∀ i, A →+* B i) (h : ∀ a : A, a ≠ 0 → ∃ i ∈ s, v i a ≠ 0) :
    ∃ i ∈ s, Function.Injective (v i) := by
  classical
  by_contra! hbad
  have ex (i) (hi : i ∈ s) : ∃ a : A, a ≠ 0 ∧ v i a = 0 := by
    obtain ⟨a,b,hab,hn⟩ := Function.not_injective_iff.mp (hbad i hi)
    exact ⟨a-b,sub_ne_zero.mpr hn,by rw [map_sub,hab,sub_self]⟩
  choose! a hn hv using ex
  obtain ⟨i,hi,hi'⟩ := h (∏ i ∈ s, a i) (Finset.prod_ne_zero_iff.mpr hn)
  apply hi'
  rw [map_prod]
  exact Finset.prod_eq_zero hi (hv i hi)

end NcCubic.Paper.Homogeneous
