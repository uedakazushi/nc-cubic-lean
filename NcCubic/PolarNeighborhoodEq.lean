/- Spreading equality of two chosen isomorphisms of moving cubics,
allowing the isomorphisms to start on an affine neighbourhood. -/
module
public import NcCubic.PolarNeighborhoodOpen
public import NcCubic.PolarAffineCover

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

variable {F G : Equation (n+1) B} (φ ψ : over F ≅ over G)

theorem test_eq (P Q : Equation (n+1) D) (l : B →+* D)
    (hF : P.form = map l F.form) (hG : Q.form = map l G.form)
    (h : change F G P Q l hF hG φ = change F G P Q l hF hG ψ)
    {Z : Scheme} (r : Z ⟶ F.hypersurface) (q : Z ⟶ Spec (CommRingCat.of D))
    (hr : r ≫ projection F = q ≫ Spec.map (ofHom l)) :
    r ≫ φ.hom.left = r ≫ ψ.hom.left := by
  let v := (transportPullback F P l hF).lift r q hr
  have hv : v ≫ transport F P l hF = r := (transportPullback F P l hF).lift_fst r q hr
  rw [← hv,Category.assoc,Category.assoc,← change_transport F G P Q l hF hG φ,
    ← change_transport F G P Q l hF hG ψ,h]

theorem equal_over_open (e : A →+* B) [IsOpenImmersion (Spec.map (ofHom e))]
    (p : Ideal A) [p.IsPrime] (l : B →+* Localization.AtPrime p)
    (hl : l.comp e = algebraMap A _)
    (P Q : Equation (n+1) (Localization.AtPrime p))
    (hF : P.form = map l F.form) (hG : Q.form = map l G.form)
    (h : change F G P Q l hF hG φ = change F G P Q l hF hG ψ) :
    ∃ t : A, t ∉ p ∧ ∀ {D : Type} [CommRing D] (d : B →+* D), IsUnit (d (e t)) →
      ∀ (U V : Equation (n+1) D) (hU : U.form = map d F.form) (hV : V.form = map d G.form),
        change F G U V d hU hV φ = change F G U V d hU hV ψ := by
  have := proper_projection F
  have := proper_projection G
  obtain ⟨t,ht,hk⟩ := eq_over_open e (projection F) (projection G) φ.hom.left ψ.hom.left
    (Over.w φ.hom) (Over.w ψ.hom) p l hl (test_eq φ ψ P Q l hF hG h)
  refine ⟨t,ht,?_⟩
  intro D _ d hd U V hU hV
  apply transport_ext G V d hV
  rw [change_transport,change_transport]
  exact hk d hd (transport F U d hU) (projection U) (transport_projection F U d hU)

end Neighborhood
end NcCubic.Paper.Moving
