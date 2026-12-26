/- Krull dimension from the two injections and transcendence degree.
Stacks 00P0 applies to both finitely generated domains. -/
module

public import NcCubic.PaperFermatChartInverse
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
public import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat

theorem trdeg_le_fraction {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (hf : Function.Injective f) :
    Algebra.trdeg ℂ (FractionRing A) ≤ Algebra.trdeg ℂ (FractionRing B) := by
  let g := (IsScalarTower.toAlgHom ℂ B (FractionRing B)).comp f
  have hg : Function.Injective g := fun _ _ h => hf (IsFractionRing.injective B (FractionRing B) h)
  let φ : FractionRing A →ₐ[ℂ] FractionRing B := IsFractionRing.liftAlgHom hg
  exact trdeg_le_of_injective φ φ.injective

theorem dimension_eq {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (g : B →ₐ[ℂ] A) (hg : Function.Injective g) :
    ringKrullDim A = ringKrullDim B := by
  rw [(ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} ℂ A
      (FractionRing A)).1,
    (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} ℂ B
      (FractionRing B)).1, le_antisymm (trdeg_le_fraction f hf) (trdeg_le_fraction g hg)]

variable {N : ℕ} (ρ : Partition N)

theorem cone_dimension : ringKrullDim (Cone ρ) = ((3*N - 8*Fintype.card (Part ρ) : ℕ) :
    WithBot ℕ∞) := by
  have : Algebra.FiniteType ℂ (Cone ρ) := Algebra.FiniteType.quotient ℂ (coneIdeal ρ)
  rw [dimension_eq (chartPullback ρ) (chartPullback_injective ρ) (parameters ρ)
      (parameters_injective ρ),
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,ENat.card_eq_coe_fintype_card,card_chart]
  rfl

theorem cone_locus_dimension :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (coneIdeal ρ : Set (Param N))) =
      ((3*N - 8*Fintype.card (Part ρ) : ℕ) : WithBot ℕ∞) :=
  (Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus _).trans (cone_dimension ρ)

end NcCubic.Paper.Fermat
