/- The compatibility test for distinguished covers is finite: it is
enough to check equality on each ring obtained by inverting a product. -/
module
public import NcCubic.PolarNeighborhoodGlue

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.Neighborhood
open Family CategoryTheory
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
    {F G : Equation (n+1) A} {s : Finset A}

def PairwiseAgreement (φ : family F G s) : Prop :=
  ∀ (t : A) (ht : t ∈ s) (u : A) (hu : u ∈ s),
    restrict (φ t ht) (invert (t*u)) (left t u) (left_comp t u) =
      restrict (φ u hu) (invert (t*u)) (right t u) (right_comp t u)

theorem restrict_twice {t u : A} (ψ : localIso F G t)
    (a : Localization.Away t →+* Localization.Away u)
    (ha : a.comp (invert t) = invert u)
    (f : A →+* B) (r : Localization.Away t →+* B) (hr : r.comp (invert t) = f)
    (e : Localization.Away u →+* B) (he : e.comp (invert u) = f) :
    restrict (restrict ψ (invert u) a ha) f e he = restrict ψ f r hr := by
  have h : e.comp a = r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc,ha,he,hr]
  exact change_comp (model F t) (model G t) (model F u) (model G u) a
    (form_factor F _ _ _ ha) (form_factor G _ _ _ ha) (F.base f) (G.base f) e
    (form_factor F _ _ _ he) (form_factor G _ _ _ he) r
    (form_factor F _ _ _ hr) (form_factor G _ _ _ hr) h ψ

theorem unit_of_factor (t : A) (f : A →+* B) (r : Localization.Away t →+* B)
    (hr : r.comp (invert t) = f) : IsUnit (f t) :=
  hr ▸ (show IsUnit ((r.comp (invert t)) t) from
    (IsLocalization.Away.algebraMap_isUnit t).map r)

theorem compatible_iff (φ : family F G s) : Compatible φ ↔ PairwiseAgreement φ := by
  refine ⟨fun h t ht u hu => h t ht u hu _ (invert (t*u))
    (left t u) (right t u) (left_comp t u) (right_comp t u),?_⟩
  intro h t ht u hu B _ f r d hr hd
  have hv : IsUnit (f (t*u)) := by
    rw [map_mul]
    exact (unit_of_factor t f r hr).mul (unit_of_factor u f d hd)
  let e : Localization.Away (t*u) →+* B := IsLocalization.Away.lift (t*u) hv
  have he : e.comp (invert (t*u)) = f := IsLocalization.Away.lift_comp _ _
  exact (restrict_twice (φ t ht) (left t u) (left_comp t u) f r hr e he).symm.trans
    ((congrArg (fun ψ => restrict (t := t*u) ψ f e he) (h t ht u hu)).trans
      (restrict_twice (φ u hu) (right t u) (right_comp t u) f d hd e he))

theorem pairwise_restriction (φ : over F ≅ over G) (s : Finset A) :
    PairwiseAgreement (F := F) (G := G) (s := s) (fun t _ => onBasic φ t) := by
  intro t _ u _
  exact (change_factor φ _ _ _ (left_comp t u)).trans
    (change_factor φ _ _ _ (right_comp t u)).symm

def descent (F G : Equation (n+1) A) (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤) :
    (over F ≅ over G) ≃ {φ : family F G s // PairwiseAgreement φ} :=
  Equiv.ofBijective
    (fun φ => ⟨fun t _ => onBasic φ t,pairwise_restriction φ s⟩)
    ⟨fun φ ψ h => eq_of_basic φ ψ s hs (fun t ht => congrFun (congrFun (congrArg Subtype.val h) t) ht),
      fun ⟨φ,hφ⟩ => by
        obtain ⟨ψ,hψ,-⟩ := glue_unique F G s hs φ ((compatible_iff φ).mpr hφ)
        exact ⟨ψ,Subtype.ext (funext fun t => funext (hψ t))⟩⟩

end NcCubic.Paper.Moving.Neighborhood
