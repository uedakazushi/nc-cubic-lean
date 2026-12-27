/- Compatibility of local isomorphisms on the distinguished overlaps,
expressed as equality of the two composites from the fibre product. -/
module
public import NcCubic.PolarNeighborhoodIntersection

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
open CategoryTheory.Limits

variable {F G : Equation (n+1) A}

abbrev localIso (F G : Equation (n+1) A) (t : A) :=
  over (model F t) ≅ over (model G t)

abbrev family (F G : Equation (n+1) A) (s : Finset A) :=
  ∀ t ∈ s, localIso F G t

abbrev restrict {t : A} (φ : localIso F G t)
    (f : A →+* B) (r : Localization.Away t →+* B) (hr : r.comp (invert t) = f) :=
  change (model F t) (model G t) (F.base f) (G.base f) r
    (form_factor F _ r f hr) (form_factor G _ r f hr) φ

def Compatible {s : Finset A} (φ : family F G s) : Prop :=
  ∀ (t : A) (ht : t ∈ s) (u : A) (hu : u ∈ s) (B : Type) [CommRing B] (f : A →+* B)
    (r : Localization.Away t →+* B) (d : Localization.Away u →+* B)
    (hr : r.comp (invert t) = f) (hd : d.comp (invert u) = f),
    restrict (φ t ht) f r hr = restrict (φ u hu) f d hd

abbrev mapOut {t : A} (φ : localIso F G t) :=
  φ.hom.left ≫ basicMap G t

theorem mapOut_restrict {t : A} (φ : localIso F G t)
    (u : A) (e : Localization.Away t →+* Localization.Away u)
    (he : e.comp (invert t) = invert u) :
    down F t u e he ≫ mapOut φ = mapOut (restrict φ (invert u) e he) := by
  have h := change_transport (model F t) (model G t) (model F u) (model G u) e
    (form_factor F _ _ _ he) (form_factor G _ _ _ he) φ
  change (restrict φ (invert u) e he).hom.left ≫ down G t u e he =
    down F t u e he ≫ φ.hom.left at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ basicMap G t) h.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (down_comp G t u e he))))

variable {s : Finset A} {φ : family F G s}

theorem Compatible.symm (h : Compatible φ) : Compatible (F := G) (G := F) (s := s)
    (fun t ht => (φ t ht).symm) := by
  intro t ht u hu B _ f r d hr hd
  have hr' := change_symm (model F t) (model G t) (F.base f) (G.base f) r
    (form_factor F _ _ _ hr) (form_factor G _ _ _ hr) (φ t ht)
  have hd' := change_symm (model F u) (model G u) (F.base f) (G.base f) d
    (form_factor F _ _ _ hd) (form_factor G _ _ _ hd) (φ u hu)
  exact hr'.trans ((congrArg Iso.symm (h t ht u hu B f r d hr hd)).trans hd'.symm)

theorem Compatible.commute (h : Compatible φ) (t : A) (ht : t ∈ s) (u : A) (hu : u ∈ s)
    {Z : Scheme} (r : Z ⟶ (model F t).hypersurface) (q : Z ⟶ (model F u).hypersurface)
    (he : r ≫ basicMap F t = q ≫ basicMap F u) :
    r ≫ mapOut (φ t ht) = q ≫ mapOut (φ u hu) := by
  obtain ⟨v,hv⟩ := overlap_lift F t u r q he
  have hr := factor_down F t (t*u) (left t u) (left_comp t u) r v hv
  have hq := factor_down F u (t*u) (right t u) (right_comp t u) q v (hv.trans he)
  have htu := h t ht u hu _ (invert (t*u)) (left t u) (right t u)
    (left_comp t u) (right_comp t u)
  rw [hr,hq,Category.assoc,Category.assoc,mapOut_restrict,mapOut_restrict,htu]

end Neighborhood
end NcCubic.Paper.Moving
