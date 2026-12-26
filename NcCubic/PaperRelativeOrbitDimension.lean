/- The same independent Plücker coordinates, omitting all weights of
the cubic, compute the dimension of the GL orbit. -/
module
public import NcCubic.PaperRelativeOrbit

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations Geometry.KoszulCoordinates

variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)

def includeTensor (N : ℕ) : Fermat.Param N →ₐ[ℂ] Ambient N :=
  mapAlgHom (Algebra.ofId ℂ (CoefficientRing N))

def includeSlots : OrbitRing e →ₐ[ℂ] ChartRing e := rename Sum.inl

def selectedMap : OrbitRing e →ₐ[ℂ] Fermat.Param N :=
  aeval fun i => Fermat.u (selected e i) -
    C (eval 0 (pull e (chart e) (coordinate e (.inl i))))

theorem chart_restrict : (pull e (chart e)).comp (includeTensor N) =
    (includeSlots e).comp (orbitMap e) := by
  rw [includeSlots]
  have ht := orbitMap_map e (fun i => (X (.inl i) : ChartRing e))
  have hr : (aeval (fun i => X (.inl i)) : OrbitRing e →ₐ[ℂ] ChartRing e) = rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [hr] at ht
  rw [ht]
  apply Fermat.algHom_ext
  intro i
  change evaluate _ _ (exteriorCoordinate i) = _
  rw [evaluate_exteriorCoordinate,Fermat.u_eval,tensorPull,Equiv.apply_symm_apply]
  rfl

theorem selector_restrict : (includeTensor N).comp (selectedMap e) = (imageMap e).comp (includeSlots e) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,selectedMap,aeval_X,includeSlots,rename_X,imageMap,map_sub,centered]
  rw [show (includeTensor N) (C (eval 0 (pull e (chart e) (coordinate e (.inl i))))) =
    algebraMap ℂ _ _ from (includeTensor N).commutes _]
  rfl

theorem orbit_independent : Function.Injective ((orbitMap e).comp (selectedMap e)) := by
  intro p q hp
  have he := congrArg (includeSlots e) hp
  have hx : (includeSlots e).comp ((orbitMap e).comp (selectedMap e)) =
      ((pull e (chart e)).comp (imageMap e)).comp (includeSlots e) := by
    rw [← AlgHom.comp_assoc,← chart_restrict,AlgHom.comp_assoc,
      selector_restrict,AlgHom.comp_assoc]
  change (includeSlots e).comp ((orbitMap e).comp (selectedMap e)) p =
    (includeSlots e).comp ((orbitMap e).comp (selectedMap e)) q at he
  rw [hx] at he
  exact rename_injective Sum.inl Sum.inl_injective (chart_independent e he)

abbrev OrbitClosure := Fermat.Param N ⧸ orbitIdeal e

def orbitEmbed : OrbitClosure e →ₐ[ℂ] OrbitRing e :=
  Ideal.Quotient.liftₐ _ (orbitMap e) (fun _ h => h)

theorem orbitEmbed_injective : Function.Injective (orbitEmbed e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr h

def orbitParameters : OrbitRing e →ₐ[ℂ] OrbitClosure e :=
  (Ideal.Quotient.mkₐ ℂ (orbitIdeal e)).comp (selectedMap e)

theorem orbitParameters_injective : Function.Injective (orbitParameters e) := by
  intro p q h
  exact orbit_independent e (congrArg (orbitEmbed e) h)

theorem orbit_dimension (hN : 3 ≤ N) :
    topologicalKrullDim (closure (orbit e)) = ((k*(3*N-8) : ℕ) : WithBot ℕ∞) := by
  have : Algebra.FiniteType ℂ (OrbitClosure e) := Algebra.FiniteType.quotient ℂ (orbitIdeal e)
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,ideal_orbit,
    Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus,
    Fermat.dimension_eq (orbitEmbed e) (orbitEmbed_injective e)
      (orbitParameters e) (orbitParameters_injective e),
    MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,ENat.card_eq_coe_fintype_card,card_slots e hN]
  rfl

end NcCubic.Paper.Relative
