/- A representative over an open subscheme that induces the specified
isomorphism at one stalk also induces it on a smaller neighbourhood. -/
module
public import NcCubic.PolarNeighborhoodPrincipal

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

theorem form_factor (F : Equation (n+1) A) (e : A →+* B) (d : B →+* D) (u : A →+* D)
    (h : d.comp e = u) : (F.base u).form = map d (F.base e).form := by
  change map u F.form = map d (map e F.form)
  rw [map_map,h]

variable {F G : Equation (n+1) A} (φ : over F ≅ over G)

theorem change_factor (e : A →+* B) (d : B →+* D) (u : A →+* D) (h : d.comp e = u) :
    change (F.base e) (G.base e) (F.base u) (G.base u) d
      (form_factor F e d u h) (form_factor G e d u h)
      (change F G (F.base e) (G.base e) e rfl rfl φ) =
        change F G (F.base u) (G.base u) u rfl rfl φ :=
  change_comp F G (F.base e) (G.base e) e rfl rfl (F.base u) (G.base u) d
    (form_factor F e d u h) (form_factor G e d u h) u rfl rfl h φ

theorem unique {φ ψ : over F ≅ over G} {g : Change (n+1) A}
    (hφ : Induces φ g) (hψ : Induces ψ g) : φ = ψ := by
  obtain ⟨_,rfl⟩ := hφ
  obtain ⟨_,rfl⟩ := hψ
  rfl

theorem representative_over_open (e : A →+* B) [IsOpenImmersion (Spec.map (ofHom e))]
    (p : Ideal A) [p.IsPrime] (l : B →+* Localization.AtPrime p)
    (hl : l.comp e = algebraMap A _) (k : Change (n+1) B)
    (hk : Change.cubic k (F.base e).form = (G.base e).form)
    (hg : Induces (atPrime φ p) (Change.base l k)) :
    ∃ t : A, t ∉ p ∧ ∀ {D : Type} [CommRing D] (d : B →+* D), IsUnit (d (e t)) →
      ∀ (u : A →+* D), d.comp e = u →
        Induces (change F G (F.base u) (G.base u) u rfl rfl φ) (Change.base d k) := by
  let v := algebraMap A (Localization.AtPrime p)
  let φ₀ := change F G (F.base e) (G.base e) e rfl rfl φ
  let ψ := RelativePGL.LinearChange.overIso (F.base e) (G.base e) k hk
  have hψ : Induces ψ k := ⟨hk,rfl⟩
  have hF := form_factor F e l v hl
  have hG := form_factor G e l v hl
  have hψ' := hψ.change (F.base v) (G.base v) l hF hG
  have heq := (change_factor φ e l v hl).trans (unique hg hψ')
  obtain ⟨t,ht,hk'⟩ := equal_over_open φ₀ ψ e p l hl (F.base v) (G.base v) hF hG heq
  refine ⟨t,ht,?_⟩
  intro D _ d hd u hu
  have hU := form_factor F e d u hu
  have hV := form_factor G e d u hu
  have hx := (hk' d hd _ _ hU hV).symm.trans (change_factor φ e d u hu)
  exact hx ▸ hψ.change (F.base u) (G.base u) d hU hV

end Neighborhood
end NcCubic.Paper.Moving
