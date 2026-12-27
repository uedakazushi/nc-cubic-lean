/- A distinguished cover of the base gives an open cover by the chosen
base-change models of the cubic.  In particular, equality of two given
isomorphisms can be tested on all local rings. -/
module
public import NcCubic.PolarNeighborhoodCover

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

variable (F : Equation (n+1) A)

abbrev basicMap (t : A) :=
  let d := algebraMap A (Localization.Away t)
  transport F (F.base d) d rfl

theorem basic_open (t : A) : IsOpenImmersion (basicMap F t) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (transportPullback F (F.base (algebraMap A (Localization.Away t))) _ rfl).flip
    (inferInstanceAs (IsOpenImmersion (Spec.map (ofHom (algebraMap A (Localization.Away t))))))

theorem basic_range (t : A) (x : F.hypersurface) (hx : t ∉ (projection F x).asIdeal) :
    ∃ y, basicMap F t y = x := by
  have hm := (PrimeSpectrum.mem_basicOpen _ _).mpr hx
  change projection F x ∈ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) at hm
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away t)] at hm
  obtain ⟨z,hz⟩ := hm
  let d := algebraMap A (Localization.Away t)
  obtain ⟨y,hy,-⟩ := Scheme.exists_preimage_of_isPullback
    (transportPullback F (F.base d) d rfl) x z hz.symm
  exact ⟨y,hy⟩

def cover (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤) : F.hypersurface.OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (↥s)
    (fun t => (F.base (algebraMap A (Localization.Away t.val))).hypersurface)
    (fun t => basicMap F t.val)
    (fun x => by
      obtain ⟨t,ht,hn⟩ := avoids_prime s hs (projection F x).asIdeal
      exact ⟨⟨t,ht⟩,basic_range F t x hn⟩)
    (fun t => basic_open F t.val)

end Neighborhood

open Neighborhood (atPrime onBasic)

variable {F G : Equation (n+1) A} (φ ψ : over F ≅ over G)

theorem eq_of_basic (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (h : ∀ t ∈ s, onBasic φ t = onBasic ψ t) : φ = ψ := by
  apply iso_ext
  apply (Neighborhood.cover F s hs).hom_ext
  intro i
  let t := (show ↥s from i).val
  let d := algebraMap A (Localization.Away t)
  change Neighborhood.basicMap F t ≫ φ.hom.left = Neighborhood.basicMap F t ≫ ψ.hom.left
  have he := congrArg (fun z => z.hom.left ≫ transport G (G.base d) d rfl) (h t i.property)
  exact (change_transport F G _ _ d rfl rfl φ).symm.trans
    (he.trans (change_transport F G _ _ d rfl rfl ψ))

theorem eq_of_stalks (h : ∀ p : Ideal A, [p.IsPrime] → atPrime φ p = atPrime ψ p) : φ = ψ := by
  obtain ⟨s,hs,he⟩ := Neighborhood.finite_cover_of_maximal
    (fun t => onBasic φ t = onBasic ψ t) (fun p hp => spread_eq φ ψ p (h p))
  exact eq_of_basic φ ψ s hs he

end NcCubic.Paper.Moving
