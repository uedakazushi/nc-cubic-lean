/- At a dominant field-valued point the differentials of the independent
parameters are independent. This uses characteristic zero, including for
fields not assumed to be finite extensions of the parameter field. -/
module

public import StacksFrontier.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open KaehlerDifferential MvPolynomial

variable {K L : Type} [Field K] [Field L]

theorem field_smooth [Algebra K L] [CharZero K] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem generic_smooth {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra A L]
    (hi : Function.Injective (algebraMap A L)) : Algebra.FormallySmooth A L := by
  let F := FractionRing A
  let _ := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := F) hi a).symm
  have : Algebra.FormallySmooth A F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth F L := field_smooth
  exact Algebra.FormallySmooth.comp A F L

variable [Algebra K L] {σ : Type} (φ : MvPolynomial σ K →ₐ[K] L)

theorem independent_D [CharZero K] (hi : Function.Injective φ) :
    LinearIndependent L (fun i => D K L (φ (X i))) := by
  let _ := φ.toAlgebra
  have : IsScalarTower K (MvPolynomial σ K) L :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Algebra.FormallySmooth (MvPolynomial σ K) L := generic_smooth hi
  have hinj := mapBaseChange_injective K (MvPolynomial σ K) L
  have hli := ((mvPolynomialBasis K σ).baseChange L).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr hinj)
  simp only [Function.comp_def, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    mapBaseChange_tmul, one_smul, map_D] at hli
  exact hli

theorem chain_D [Fintype σ] (p : MvPolynomial σ K) :
    D K L (φ p) = ∑ i, φ (pderiv i p) • D K L (φ (X i)) := by
  let _ := φ.toAlgebra
  have : IsScalarTower K (MvPolynomial σ K) L :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have he := congrArg (KaehlerDifferential.map K K (MvPolynomial σ K) L)
    ((mvPolynomialBasis K σ).sum_repr (D K (MvPolynomial σ K) p))
  simp only [map_sum, map_smul, mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply, map_D] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (IsScalarTower.algebraMap_smul L (pderiv i p) (D K L (φ (X i)))).symm

end NcCubic.Paper.ResidualZero
