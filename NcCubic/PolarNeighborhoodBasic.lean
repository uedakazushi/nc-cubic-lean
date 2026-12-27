/- The distinguished neighbourhood is tested by any scheme over its
spectrum, so it applies to a chosen base-change model of a hypersurface. -/
module
public import NcCubic.PolarNeighborhoodLimit

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.Neighborhood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CommRingCat (ofHom)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme} {R : CommRingCat}

theorem stalk_map_eq (p : PrimeSpectrum R) :
    Spec.map (Spec.stalkIso R p).inv ≫
      Spec.map (ofHom (algebraMap R (Localization.AtPrime p.asIdeal))) =
        (Spec R).fromSpecStalk p := by
  rw [← Spec.map_comp,Spec.algebraMap_stalkIso_inv,Spec.fromSpecStalk_eq]

theorem to_open (f : X ⟶ Spec R) (a b : X ⟶ Y) (U : (Spec R).Opens)
    (h : (f ⁻¹ᵁ U).ι ≫ a = (f ⁻¹ᵁ U).ι ≫ b)
    {Z : Scheme} (r : Z ⟶ X) (hr : ∀ z, f (r z) ∈ U) :
    r ≫ a = r ≫ b := by
  have hv : Set.range r ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact hr z
  let v := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι r hv
  have ht := congrArg (v ≫ ·) h
  rw [← Category.assoc,← Category.assoc,show v ≫ _ = r from IsOpenImmersion.lift_fac _ _ _] at ht
  exact ht

theorem eq_on_principal (f : X ⟶ Spec R) [QuasiCompact f] [QuasiSeparated f]
    (g : Y ⟶ Spec R) [LocallyOfFiniteType g] (a b : X ⟶ Y)
    (ha : a ≫ g = f) (hb : b ≫ g = f) (p : PrimeSpectrum R)
    (h : ∀ {Z : Scheme} (r : Z ⟶ X) (q : Z ⟶ Spec (CommRingCat.of (Localization.AtPrime p.asIdeal))),
      r ≫ f = q ≫ Spec.map (ofHom (algebraMap R _)) → r ≫ a = r ≫ b) :
    ∃ t : R, t ∉ p.asIdeal ∧ ∀ {Z : Scheme} (r : Z ⟶ X)
      (q : Z ⟶ Spec (CommRingCat.of (Localization.Away t))),
      r ≫ f = q ≫ Spec.map (ofHom (algebraMap R _)) → r ≫ a = r ≫ b := by
  have hh : pullback.fst f ((Spec R).fromSpecStalk p) ≫ a =
      pullback.fst f ((Spec R).fromSpecStalk p) ≫ b := by
    apply h _ (pullback.snd f ((Spec R).fromSpecStalk p) ≫ Spec.map (Spec.stalkIso R p).inv)
    rw [Category.assoc,stalk_map_eq,pullback.condition]
  obtain ⟨U,hp,he⟩ := eq_near f p g a b ha hb hh
  obtain ⟨_,⟨t,rfl⟩,ht,hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (show IsOpen (U.carrier : Set (PrimeSpectrum R)) from U.isOpen) p hp
  refine ⟨t,ht,fun r q hr => to_open f a b U he r fun z => hle ?_⟩
  rw [← Scheme.Hom.comp_apply,hr,Scheme.Hom.comp_apply]
  change _ ∈ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum R))
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away t)]
  exact ⟨q z,rfl⟩

end NcCubic.Paper.Moving.Neighborhood
