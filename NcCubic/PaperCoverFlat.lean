/- Finite free graded algebras on the standard projective charts. -/
module
public import NcCubic.PaperCoverQuadrics
public import NcCubic.PaperThickeningChart
public import Mathlib.RingTheory.TensorProduct.Quotient
public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open HomogeneousLocalization DegreeOneChart

variable {R S U V E : Type*} [CommRing R] [CommRing S] [CommRing U] [CommRing V]

/-- Freeness with specified basis index, for a specified structure homomorphism. -/
def FreeOn (φ : R →+* S) (E : Type*) : Prop :=
  let _ := φ.toAlgebra
  Nonempty (Module.Basis E R S)

variable {φ : R →+* S}

theorem freeOn_algebraMap [Algebra R S] (b : Module.Basis E R S) :
    FreeOn (algebraMap R S) E := by
  unfold FreeOn
  rw [toAlgebra_algebraMap]
  exact ⟨b⟩

theorem FreeOn.transport (h : FreeOn φ E) (ψ : U →+* V)
    (e : R ≃+* U) (g : S ≃+* V) (hc : ∀ r, g (φ r) = ψ (e r)) : FreeOn ψ E := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp e.toRingHom).toAlgebra
  obtain ⟨b⟩ := h
  let f : S ≃ₐ[R] V := AlgEquiv.ofRingEquiv (f := g) hc
  exact ⟨(b.map f.toLinearEquiv).mapCoeffs e (fun r x => rfl)⟩

theorem FreeOn.finite [Finite E] (h : FreeOn φ E) : φ.Finite := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := h
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis b)

theorem FreeOn.flat (h : FreeOn φ E) : φ.Flat := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := h
  let _ := Module.Free.of_basis b
  exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free

theorem FreeOn.ringKrullDim [Finite E] [Nonempty E] [Nontrivial R]
    (h : FreeOn φ E) : ringKrullDim S = ringKrullDim R := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := h
  let _ := Module.Free.of_basis b
  let _ := Module.Finite.of_basis b
  obtain ⟨i⟩ := ‹Nonempty E›
  let _ : Nontrivial S := ⟨b i, 0, b.ne_zero i⟩
  let _ := Module.Free.instFaithfulSMulOfNontrivial R S
  exact (Algebra.IsIntegral.ringKrullDim_eq R S).symm

theorem FreeOn.quotient (h : FreeOn φ E) (J : Ideal R) :
    FreeOn (Ideal.quotientMap (J.map φ) φ Ideal.le_comap_map) E := by
  let _ := φ.toAlgebra
  obtain ⟨b⟩ := h
  let f := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S J
  exact freeOn_algebraMap ((b.baseChange (R := R) (R ⧸ J)).map f.symm.toLinearEquiv)

theorem FreeOn.quotient_eq (h : FreeOn φ E) (J : Ideal R) (I : Ideal S)
    (he : I = J.map φ) :
    FreeOn (Ideal.quotientMap (I := J) I φ (by rw [he]; exact Ideal.le_comap_map)) E := by
  subst I
  exact h.quotient J

section graded
variable {σ τ : Type*} [SetLike σ R] [SetLike τ S] [AddSubgroupClass σ R] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) {s : R} (hs : s ∈ 𝒜 1)

/-- Dehomogenization commutes with graded maps, including on inhomogeneous sums. -/
theorem dehom_natural (x : R) :
    Away.map f s (dehom 𝒜 hs x) = dehom ℬ (GradedRingHom.map_mem f hs) (f x) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous i a =>
    rw [dehom_of_mem 𝒜 hs a.2, dehom_of_mem ℬ (GradedRingHom.map_mem f hs) (a := f a)
      (GradedRingHom.map_mem f a.2), Away.map_mk]

theorem chartEquiv_symm_mk (y : R) :
    (chartEquiv 𝒜 hs).symm (Ideal.Quotient.mk _ y) = dehom 𝒜 hs y :=
  (RingEquiv.symm_apply_eq _).mpr (chartEquiv_dehom 𝒜 hs y).symm

theorem free_away (h : FreeOn (f : R →+* S) E) (hs : s ∈ 𝒜 1) :
    FreeOn (Away.map f s) E := by
  let J := Ideal.span ({s - 1} : Set R)
  let I := Ideal.span ({f s - 1} : Set S)
  have he : I = J.map (f : R →+* S) := by
    unfold I J
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]
    rfl
  apply (h.quotient_eq J I he).transport _ (chartEquiv 𝒜 hs).symm
    (chartEquiv ℬ (GradedRingHom.map_mem f hs)).symm
  intro r
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  change (chartEquiv ℬ _).symm (Ideal.Quotient.mk _ (f x)) =
    Away.map f s ((chartEquiv 𝒜 _).symm (Ideal.Quotient.mk _ x))
  rw [chartEquiv_symm_mk, chartEquiv_symm_mk, dehom_natural]

end graded

open MvPolynomial in
theorem HasParameterBasis.freeOn {σ τ : Type*} {K : Type*} [Field K] {u : τ → σ}
    {I : Ideal (MvPolynomial σ K)} (h : HasParameterBasis u I E) :
    FreeOn (parameterMap u I) E := by
  obtain ⟨_,b,_⟩ := h
  exact ⟨b⟩

end NcCubic.Paper.CriticalCover
