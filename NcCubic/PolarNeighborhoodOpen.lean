/- A principal refinement may be chosen in the original coefficient ring
even if the two morphisms were only defined over an affine open. -/
module
public import NcCubic.PolarNeighborhoodBasic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.Neighborhood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CommRingCat (ofHom)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

theorem eq_over_open (e : A →+* B) [IsOpenImmersion (Spec.map (ofHom e))]
    (f : X ⟶ Spec (CommRingCat.of B)) [QuasiCompact f] [QuasiSeparated f]
    (g : Y ⟶ Spec (CommRingCat.of B)) [LocallyOfFiniteType g]
    (a b : X ⟶ Y) (ha : a ≫ g = f) (hb : b ≫ g = f)
    (p : Ideal A) [p.IsPrime] (l : B →+* Localization.AtPrime p)
    (hl : l.comp e = algebraMap A _)
    (h : ∀ {Z : Scheme} (r : Z ⟶ X) (q : Z ⟶ Spec (CommRingCat.of (Localization.AtPrime p))),
      r ≫ f = q ≫ Spec.map (ofHom l) → r ≫ a = r ≫ b) :
    ∃ t : A, t ∉ p ∧ ∀ {D : Type} [CommRing D] (d : B →+* D), IsUnit (d (e t)) →
      ∀ {Z : Scheme} (r : Z ⟶ X) (q : Z ⟶ Spec (CommRingCat.of D)),
        r ≫ f = q ≫ Spec.map (ofHom d) → r ≫ a = r ≫ b := by
  have he := eq_on_principal (f ≫ Spec.map (ofHom e)) (g ≫ Spec.map (ofHom e)) a b
    (by rw [← Category.assoc,ha]) (by rw [← Category.assoc,hb])
    (⟨p,inferInstance⟩ : PrimeSpectrum A) (by
      intro Z r q hr
      apply h r q
      apply (cancel_mono (Spec.map (ofHom e))).mp
      rw [Category.assoc,Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hl]
      exact hr)
  obtain ⟨t,ht,hk⟩ := he
  refine ⟨t,ht,?_⟩
  intro D _ d hd Z r q hr
  let m : Localization.Away t →+* D :=
    IsLocalization.Away.lift t (show IsUnit ((d.comp e) t) from hd)
  have hm : m.comp (algebraMap A _) = d.comp e := IsLocalization.Away.lift_comp _ _
  apply hk r (q ≫ Spec.map (ofHom m))
  rw [← Category.assoc,hr,Category.assoc,Category.assoc,
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,hm]

end NcCubic.Paper.Moving.Neighborhood
