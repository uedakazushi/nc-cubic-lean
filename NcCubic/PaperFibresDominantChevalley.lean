/- Chevalley on affine charts, with an explicit specialization argument
returning actual complex points of the open part of each fibre. -/
module
public import NcCubic.PaperFibresDominantConstructible
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial Filter Topology
variable {σ I : Type}

/-- Forget the source variables in the graph of a chart map. -/
def projection (σ I : Type) : MvPolynomial I ℂ →+* MvPolynomial (σ ⊕ I) ℂ :=
  (rename Sum.inr).toRingHom

theorem projection_finite [Finite σ] [Finite I] : (projection σ I).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial I ℂ))
  have he : (projection σ I).comp (algebraMap ℂ (MvPolynomial I ℂ)) =
      algebraMap ℂ (MvPolynomial (σ ⊕ I) ℂ) :=
    AlgHom.comp_algebraMap (rename Sum.inr)
  rw [he,RingHom.finiteType_algebraMap]
  infer_instance

theorem projection_closedPoint (x : σ → ℂ) (z : I → ℂ) :
    PrimeSpectrum.comap (projection σ I) (closedPoint (Sum.elim x z)) = closedPoint z := by
  apply PrimeSpectrum.ext
  ext Q
  change eval (Sum.elim x z) (rename Sum.inr Q) = 0 ↔ eval z Q = 0
  rw [eval_rename]
  rfl

/-- Specialization within a chosen principal open. -/
theorem specialize [Finite σ] (q : Spectrum σ) {D : MvPolynomial σ ℂ}
    (hD : D ∉ q.asIdeal) :
    ∃ x : σ → ℂ, eval x D ≠ 0 ∧ ∀ Q ∈ q.asIdeal, eval x Q = 0 := by
  by_contra hn
  apply hD
  rw [← q.isPrime.radical,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_eq_eval]
  by_contra h
  apply hn
  refine ⟨x,h,?_⟩
  intro Q hQ
  simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx Q hQ

variable (E : Set (MvPolynomial (σ ⊕ I) ℂ)) (D : MvPolynomial (σ ⊕ I) ℂ)

def image : Set (Spectrum I) :=
  PrimeSpectrum.comap (projection σ I) ''
    (PrimeSpectrum.zeroLocus E ∩ (PrimeSpectrum.basicOpen D : Set (Spectrum (σ ⊕ I))))

def hasSolution (z : I → ℂ) : Prop :=
  ∃ x : σ → ℂ, eval (Sum.elim x z) D ≠ 0 ∧ ∀ Q ∈ E, eval (Sum.elim x z) Q = 0

variable [Finite σ] [Finite I]

theorem constructible_image : IsConstructible (image E D) := by
  apply PrimeSpectrum.isConstructible_comap_image projection_finite
  refine IsConstructible.inter ?_ PrimeSpectrum.isConstructible_basicOpen
  apply IsConstructible.of_compl
  exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus E).isOpen_compl

/-- A prime over an evaluation ideal need not be maximal. We specialize
without changing the target coordinates or annihilating D. -/
theorem solution_iff (z : I → ℂ) : hasSolution E D z ↔ closedPoint z ∈ image E D := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨closedPoint (Sum.elim x z),⟨?_,hx⟩,projection_closedPoint x z⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr fun g hg => he g hg
  rintro ⟨q,⟨hE,hD⟩,hq⟩
  obtain ⟨w,hw,ha⟩ := specialize q ((PrimeSpectrum.mem_basicOpen _ _).mp hD)
  have he (i : I) : w (Sum.inr i) = z i := by
    let p : MvPolynomial I ℂ := X i - C (z i)
    have hp : p ∈ (closedPoint z).asIdeal := by
      change eval z p = 0
      simp [p]
    rw [← hq] at hp
    have hv := ha (rename Sum.inr p) hp
    simpa [eval_rename,p,sub_eq_zero] using hv
  have hwz : Sum.elim (w ∘ Sum.inl) z = w := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (he i).symm
  refine ⟨w ∘ Sum.inl,by rwa [hwz],?_⟩
  intro Q hQ
  rw [hwz]
  exact ha Q ((PrimeSpectrum.mem_zeroLocus _ _).mp hE hQ)

theorem general_solution [Fintype I] {z : I → ℂ}
    (h : ∀ᶠ y in 𝓝 z, hasSolution E D y) : DenseOpen (hasSolution E D) := by
  have h' : ∀ᶠ y in 𝓝 z, closedPoint y ∈ image E D :=
    h.mono fun y hy => (solution_iff E D y).mp hy
  exact (contains_open (constructible_image E D) h').mono
    fun y hy => (solution_iff E D y).mpr hy

end NcCubic.Paper.Fibres.Dominant
