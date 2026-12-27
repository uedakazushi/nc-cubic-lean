/- A linear representative in a local ring spreads to one principal
neighbourhood. The extended change retains the prescribed germ. -/
module
public import NcCubic.PolarNeighborhoodFactor
public import NcCubic.PolarSpread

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
open Neighborhood (atPrime onBasic)
open Spread (germ germ_comp nextMap next_comp next_algebraMap germ_next Neighbourhood)

variable {F G : Equation (n+1) A} (φ : over F ≅ over G)
  (p : Ideal A) [p.IsPrime]

theorem spread_induces (g : Change (n+1) (Localization.AtPrime p))
    (hg : Induces (atPrime φ p) g) :
    ∃ (t : A) (ht : t ∉ p) (k : Change (n+1) (Localization.Away t)),
      Induces (onBasic φ t) k ∧ Change.base (germ p ⟨t,ht⟩) k = g := by
  obtain ⟨t,ht,f,k,hf,hk,he⟩ := spread F G p g hg.choose
  let v : p.primeCompl := ⟨t,ht⟩
  have hfg : f = germ p v := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    exact hf.trans (germ_comp p v).symm
  have ha : Induces (atPrime φ p) (Change.base f k) := he.symm ▸ hg
  obtain ⟨s,hs,hl⟩ := Neighborhood.representative_over_open φ
    (algebraMap A (Localization.Away t)) p f hf k hk ha
  let w : p.primeCompl := ⟨s,hs⟩
  have hu : IsUnit (nextMap p v w (algebraMap A _ s)) := by
    rw [next_algebraMap]
    exact IsLocalization.Away.isUnit_of_dvd (t * s) (dvd_mul_left _ _)
  refine ⟨↑(v*w),(v*w).property,Change.base (nextMap p v w) k,
    hl _ hu _ (next_comp p v w),?_⟩
  change Change.base (germ p (v*w)) (Change.base (nextMap p v w) k) = g
  rw [Change.base_comp,germ_next,← hfg,he]

theorem spread_linear (h : IsLinear (atPrime φ p)) :
    ∃ t : A, t ∉ p ∧ IsLinear (onBasic φ t) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨t,ht,k,hk,-⟩ := spread_induces φ p g hg
  exact ⟨t,ht,k,hk⟩

end NcCubic.Paper.Moving
