/- Equality after localization at a prime descends to equality after
inverting one element outside that prime, in the scheme category. -/
module
public import NcCubic.PolarNeighborhoodEq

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

variable {F G : Equation (n+1) A} (φ ψ : over F ≅ over G)

namespace Neighborhood

abbrev atPrime (p : Ideal A) [p.IsPrime] :=
  let l := algebraMap A (Localization.AtPrime p)
  change F G (F.base l) (G.base l) l rfl rfl φ

abbrev onBasic (t : A) :=
  let d := algebraMap A (Localization.Away t)
  change F G (F.base d) (G.base d) d rfl rfl φ

end Neighborhood

open Neighborhood (atPrime onBasic)

theorem spread_eq (p : Ideal A) [p.IsPrime] (h : atPrime φ p = atPrime ψ p) :
    ∃ t : A, t ∉ p ∧ onBasic φ t = onBasic ψ t := by
  let l := algebraMap A (Localization.AtPrime p)
  have : IsOpenImmersion (Spec.map (ofHom (RingHom.id A))) := by
    change IsOpenImmersion (Spec.map (𝟙 (CommRingCat.of A)))
    rw [Spec.map_id]
    infer_instance
  obtain ⟨t,ht,hk⟩ := Neighborhood.equal_over_open φ ψ (RingHom.id A) p l rfl
    (F.base l) (G.base l) rfl rfl h
  let d := algebraMap A (Localization.Away t)
  exact ⟨t,ht,hk d (IsLocalization.Away.algebraMap_isUnit t) (F.base d) (G.base d) rfl rfl⟩

end NcCubic.Paper.Moving
