/- Factor a map from a finite-type complex algebra to an arbitrary
local algebra through a noetherian local ring with complex residue.
The chosen maximal ideal may properly contain the contracted prime. -/
module
public import NcCubic.PaperAutClopen
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open SchemeAut.Constant IsLocalRing
variable {A S : Type} [CommRing A] [CommRing S] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] [IsLocalRing A]

theorem local_factor (f : S →+* A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : IsLocalRing B)
      (_ : IsNoetherianRing B) (e : B →+* ℂ), Function.Surjective e ∧
      ∃ (u : S →+* B) (v : B →+* A), v.comp u = f := by
  have hI : (Ideal.comap f (maximalIdeal A)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hI.ne_top
  let x : PrimeSpectrum S := ⟨m,hm.isPrime⟩
  obtain ⟨p,hp⟩ := closed_complexPoint x ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hm)
  have hu (z : m.primeCompl) : IsUnit (f z.val) :=
    notMem_maximalIdeal.mp fun h => z.property (hle h)
  have hp' (z : m.primeCompl) : IsUnit (p.toRingHom z.val) := by
    have hz : x ∈ PrimeSpectrum.basicOpen z.val := (PrimeSpectrum.mem_basicOpen _ _).mpr z.property
    rw [← hp,complexPoint_mem] at hz
    exact isUnit_iff_ne_zero.mpr hz
  let B := Localization.AtPrime m
  let _ : Algebra ℂ B := ((algebraMap S B).comp (algebraMap ℂ S)).toAlgebra
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B
    (Algebra.FiniteType.isNoetherianRing ℂ S)
  refine ⟨B,inferInstance,inferInstance,inferInstance,this,IsLocalization.lift hp',?_,
    algebraMap S B,IsLocalization.lift hu,IsLocalization.lift_comp hu⟩
  intro z
  refine ⟨algebraMap S B (algebraMap ℂ S z),?_⟩
  rw [IsLocalization.lift_eq]
  exact p.commutes z

end NcCubic.Paper.Moving
