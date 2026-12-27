/- Stalkwise linearity is equivalent to realization by changes of
coordinates on a finite distinguished cover of the coefficient scheme. -/
module
public import NcCubic.PolarNeighborhoodLinear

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
open Neighborhood (atPrime onBasic change_factor form_factor)
open Spread (germ germ_comp)

variable {F G : Equation (n+1) A} (φ : over F ≅ over G)

namespace Neighborhood

theorem finite_cover_of_maximal (P : A → Prop)
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ t : A, t ∉ p ∧ P t) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, P t := by
  have htop : Ideal.span {x | P x} = ⊤ := by
    by_contra hn
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨t,ht,hP⟩ := h p hp
    exact ht (hle (Ideal.subset_span hP))
  obtain ⟨s,hs,hm⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp htop)
  exact ⟨s,(Ideal.eq_top_iff_one _).mpr hm,fun _ hx => hs hx⟩

theorem avoids_prime (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (p : Ideal A) [hp : p.IsPrime] : ∃ t ∈ s, t ∉ p := by
  by_contra! h
  have hle : Ideal.span (s : Set A) ≤ p := Ideal.span_le.mpr fun t ht => h t ht
  exact hp.ne_top (top_unique (hs ▸ hle))

theorem linear_at (t : A) (h : IsLinear (onBasic φ t))
    (p : Ideal A) [p.IsPrime] (ht : t ∉ p) : IsLinear (atPrime φ p) := by
  let e := algebraMap A (Localization.Away t)
  let v := algebraMap A (Localization.AtPrime p)
  let d := germ p ⟨t,ht⟩
  have hd : d.comp e = v := germ_comp p _
  have hv := h.change (F.base v) (G.base v) d
    (form_factor F e d v hd) (form_factor G e d v hd)
  exact (congrArg IsLinear (change_factor φ e d v hd)).mp hv

end Neighborhood

theorem finite_linear_cover (h : ∀ p : Ideal A, [p.IsPrime] → IsLinear (atPrime φ p)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, IsLinear (onBasic φ t) := by
  apply Neighborhood.finite_cover_of_maximal
  intro p hp
  exact spread_linear φ p (h p)

theorem linear_stalks_iff :
    (∀ p : Ideal A, [p.IsPrime] → IsLinear (atPrime φ p)) ↔
      ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, IsLinear (onBasic φ t) := by
  refine ⟨finite_linear_cover φ,?_⟩
  rintro ⟨s,hs,ht⟩ p hp
  obtain ⟨t,hm,hn⟩ := Neighborhood.avoids_prime s hs p
  exact Neighborhood.linear_at φ t (ht t hm) p hn

end NcCubic.Paper.Moving
