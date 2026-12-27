/- Double intersections of distinguished opens, using the canonical
transport maps between the chosen models of the hypersurface. -/
module
public import NcCubic.PolarNeighborhoodExt

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open SchemeAut (transport transport_projection transportPullback)

variable {D : Type} [CommRing D]

namespace Neighborhood

abbrev invert (t : A) := algebraMap A (Localization.Away t)
abbrev model (F : Equation (n+1) A) (t : A) := F.base (invert t)

variable (F : Equation (n+1) A) (t u : A)

theorem basic_range_iff (x : F.hypersurface) :
    x ∈ Set.range (basicMap F t) ↔ t ∉ (projection F x).asIdeal := by
  refine ⟨?_,basic_range F t x⟩
  rintro ⟨z,rfl⟩
  have hx : PrimeSpectrum.comap (invert t) (projection (model F t) z) ∈
      (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) := by
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away t)]
    exact ⟨_,rfl⟩
  rw [← Scheme.Hom.comp_apply]
  change t ∉ ((transport F (model F t) (invert t) rfl ≫ projection F) z).asIdeal
  rw [transport_projection]
  exact hx

theorem overlap_lift {Z : Scheme} (r : Z ⟶ (model F t).hypersurface)
    (q : Z ⟶ (model F u).hypersurface)
    (h : r ≫ basicMap F t = q ≫ basicMap F u) :
    ∃ v : Z ⟶ (model F (t*u)).hypersurface,
      v ≫ basicMap F (t*u) = r ≫ basicMap F t := by
  have hr : Set.range (r ≫ basicMap F t) ⊆ Set.range (basicMap F (t*u)) := by
    rintro _ ⟨z,rfl⟩
    have ht := (basic_range_iff F t ((r ≫ basicMap F t) z)).mp ⟨r z,rfl⟩
    have hu := (basic_range_iff F u ((r ≫ basicMap F t) z)).mp (by rw [h]; exact ⟨q z,rfl⟩)
    rw [basic_range_iff]
    exact fun hm => ((projection F _).isPrime.mem_or_mem hm).elim ht hu
  have := basic_open F (t*u)
  exact ⟨_,IsOpenImmersion.lift_fac _ _ hr⟩

abbrev left : Localization.Away t →+* Localization.Away (t*u) :=
  IsLocalization.Away.awayToAwayRight t u

abbrev right : Localization.Away u →+* Localization.Away (t*u) :=
  IsLocalization.Away.awayToAwayLeft u t

theorem left_comp : (left t u).comp (invert t) = invert (t*u) :=
  RingHom.ext (IsLocalization.Away.awayToAwayRight_eq t u)

theorem right_comp : (right t u).comp (invert u) = invert (t*u) :=
  RingHom.ext (IsLocalization.Away.awayToAwayLeft_eq u t)

abbrev down (e : Localization.Away t →+* Localization.Away u)
    (he : e.comp (invert t) = invert u) :=
  transport (model F t) (model F u) e (form_factor F _ _ _ he)

theorem down_comp (e : Localization.Away t →+* Localization.Away u)
    (he : e.comp (invert t) = invert u) :
    down F t u e he ≫ basicMap F t = basicMap F u :=
  SchemeAut.transport_comp F (model F t) (invert t) rfl (model F u)
    e (form_factor F _ _ _ he) (invert u) rfl he

theorem factor_down (e : Localization.Away t →+* Localization.Away u)
    (he : e.comp (invert t) = invert u) {Z : Scheme}
    (r : Z ⟶ (model F t).hypersurface) (v : Z ⟶ (model F u).hypersurface)
    (h : v ≫ basicMap F u = r ≫ basicMap F t) :
    r = v ≫ down F t u e he := by
  have := basic_open F t
  apply (cancel_mono (basicMap F t)).mp
  rw [Category.assoc,down_comp]
  exact h.symm

end Neighborhood
end NcCubic.Paper.Moving
