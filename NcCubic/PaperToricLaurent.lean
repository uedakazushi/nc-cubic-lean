/- A universal unit tuple in a localization of a polynomial ring. Its
Krull dimension is at most the rank of the torus. -/
module
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Toric
open MvPolynomial
abbrev Tuple (n : ℕ) (R : Type) [CommRing R] := Fin n → Rˣ

def transport {n : ℕ} {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R →ₐ[ℂ] S) (t : Tuple n R) : Tuple n S := fun i => Units.map e (t i)
theorem transport_comp {n : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] (e : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] T)
    (t : Tuple n R) : transport g (transport e t) = transport (g.comp e) t := rfl

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
def product (n : ℕ) : Poly n := ∏ i, X i
abbrev Laurent (n : ℕ) := Localization.Away (product n)

theorem coord_isUnit (n : ℕ) (i : Fin n) :
    IsUnit (algebraMap (Poly n) (Laurent n) (X i)) := by
  have h : IsUnit (algebraMap (Poly n) (Laurent n) (product n)) :=
    IsLocalization.Away.algebraMap_isUnit (product n)
  change IsUnit (algebraMap (Poly n) (Laurent n) (∏ j, X j)) at h
  rw [map_prod,IsUnit.prod_univ_iff] at h
  exact h i

def universal (n : ℕ) : Tuple n (Laurent n) := fun i => (coord_isUnit n i).unit

theorem realize {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (t : Tuple n R) :
    ∃ e : Laurent n →ₐ[ℂ] R, transport e (universal n) = t := by
  let v : Poly n →ₐ[ℂ] R := aeval (fun i => (t i : R))
  have hv : IsUnit (v (product n)) := by
    rw [product,map_prod,IsUnit.prod_univ_iff]
    intro i
    rw [show v (X i) = (t i : R) by simp [v]]
    exact (t i).isUnit
  refine ⟨IsLocalization.Away.liftAlgHom (product n) hv,?_⟩
  ext i
  change (IsLocalization.Away.liftAlgHom (product n) hv : Laurent n →ₐ[ℂ] R)
    (algebraMap (Poly n) (Laurent n) (X i)) = _
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  simp [v]

theorem dimension_le (n : ℕ) : ringKrullDim (Laurent n) ≤ n := by
  have h : ringKrullDim (Laurent n) ≤ ringKrullDim (Poly n) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (Poly n) (Laurent n)))
      (Monotone.strictMono_of_injective (fun _ _ hab ↦ Ideal.comap_mono hab)
        (PrimeSpectrum.localization_comap_injective (Laurent n) (Submonoid.powers (product n))))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at h
  exact h

end NcCubic.Paper.Toric
