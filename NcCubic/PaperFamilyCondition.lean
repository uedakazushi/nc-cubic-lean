/- The open is defined by absence of a nontrivial common zero of
the partials, allowing residue extensions. Its pullback property uses
surjectivity on points of a scheme fibre product. -/
module
public import NcCubic.PaperFamilySmooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial AlgebraicGeometry
variable {N : ℕ} {A : Type*} [CommRing A]

def smoothLocus (F : Form N A) : Set (PrimeSpectrum A) :=
  {x | ∀ P : PrimeSpectrum (Form N A), PrimeSpectrum.comap C P = x →
    gradientIdeal F ≤ P.asIdeal → ∀ i, X i ∈ P.asIdeal}

theorem smoothGradient_iff (F : Form N A) :
    SmoothGradient F ↔ smoothLocus F = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h x P _ hp i
    exact (P.isPrime.radical_le_iff.mpr hp) (h i)
  · intro h i
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro I ⟨hI,hp⟩
    exact h _ ⟨I,hp⟩ rfl hI i

universe u
section Base
variable {R S : Type u} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem polynomial_pullback (f : R →+* S) (x : PrimeSpectrum S) (P : PrimeSpectrum (Form N R))
    (he : PrimeSpectrum.comap C P = PrimeSpectrum.comap f x) :
    ∃ Q : PrimeSpectrum (Form N S), PrimeSpectrum.comap C Q = x ∧
      PrimeSpectrum.comap (map f) Q = P := by
  let := f.toAlgebra
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout
    R S (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) S))
  exact Scheme.exists_preimage_of_isPullback h x P he.symm

theorem smoothLocus_base (f : R →+* S) (F : Form N R) :
    smoothLocus (map f F) = PrimeSpectrum.comap f ⁻¹' smoothLocus F := by
  ext x
  constructor
  · intro hx P he hp i
    obtain ⟨Q,hQ,rfl⟩ := polynomial_pullback f x P he
    have hg : gradientIdeal (map f F) ≤ Q.asIdeal := by
      rw [gradient_base,Ideal.map_le_iff_le_comap]
      exact hp
    change map f (X i) ∈ Q.asIdeal
    rw [map_X]
    exact hx Q hQ hg i
  · intro hx Q he hq i
    rw [gradient_base,Ideal.map_le_iff_le_comap] at hq
    have he' : PrimeSpectrum.comap C (PrimeSpectrum.comap (map f) Q) =
        PrimeSpectrum.comap f x := by
      rw [← he]
      ext a
      change map f (C a) ∈ Q.asIdeal ↔ C (f a) ∈ Q.asIdeal
      rw [map_C]
    have h := hx (PrimeSpectrum.comap (map f) Q) he' hq i
    change map f (X i) ∈ Q.asIdeal at h
    rwa [map_X] at h

theorem smooth_base_iff (f : R →+* S) (F : Form N R) :
    SmoothGradient (map f F) ↔ Set.range (PrimeSpectrum.comap f) ⊆ smoothLocus F := by
  rw [smoothGradient_iff,smoothLocus_base,Set.preimage_eq_univ_iff]

end Base
end NcCubic.Paper.Family
