/- Effective gluing of isomorphisms over finite distinguished covers
of the coefficient spectrum. Every map is a map of schemes over the base. -/
module
public import NcCubic.PolarNeighborhoodArrow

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
open Neighborhood (onBasic model invert form_factor Compatible family
  cancel_of_local projection_of_local)

variable (F G : Equation (n+1) A) (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)

include hs in
theorem glue_unique (φ : family F G s) (h : Compatible φ) :
    ∃! ψ : over F ≅ over G, ∀ t (ht : t ∈ s), onBasic ψ t = φ t ht := by
  obtain ⟨a,ha⟩ := h.exists_hom hs
  obtain ⟨b,hb⟩ := h.symm.exists_hom hs
  have hab := cancel_of_local (φ := φ) hs a b ha hb
  have hba := cancel_of_local (φ := fun t ht => (φ t ht).symm) hs b a hb ha
  let ψ : over F ≅ over G := Over.isoMk (show F.hypersurface ≅ G.hypersurface from ⟨a,b,hab,hba⟩)
    (projection_of_local (φ := φ) hs a ha)
  have hψ (t : A) (ht : t ∈ s) : onBasic ψ t = φ t ht :=
    change_eq F G (model F t) (model G t) (invert t) rfl rfl ψ (φ t ht) (ha t ht).symm
  exact ⟨ψ,hψ,fun χ hχ => eq_of_basic χ ψ s hs fun t ht => (hχ t ht).trans (hψ t ht).symm⟩

include hs in
theorem glue (φ : ∀ t ∈ s, over (F.base (algebraMap A (Localization.Away t))) ≅
    over (G.base (algebraMap A (Localization.Away t))))
    (h : ∀ (t : A) (ht : t ∈ s) (u : A) (hu : u ∈ s) (B : Type) [CommRing B] (f : A →+* B)
      (r : Localization.Away t →+* B) (d : Localization.Away u →+* B)
      (hr : r.comp (algebraMap A _) = f) (hd : d.comp (algebraMap A _) = f),
      change _ _ (F.base f) (G.base f) r
          (form_factor F _ r f hr) (form_factor G _ r f hr) (φ t ht) =
        change _ _ (F.base f) (G.base f) d
          (form_factor F _ d f hd) (form_factor G _ d f hd) (φ u hu)) :
    ∃ ψ : over F ≅ over G, ∀ t (ht : t ∈ s), onBasic ψ t = φ t ht :=
  (glue_unique F G s hs φ h).exists

end NcCubic.Paper.Moving
