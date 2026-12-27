/- Gluing maps and their inverses on the chosen cover of the source. -/
module
public import NcCubic.PolarNeighborhoodCompat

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

variable {F G : Equation (n+1) A} {s : Finset A} {φ : family F G s}

theorem Compatible.exists_hom (h : Compatible φ) (hs : Ideal.span (s : Set A) = ⊤) :
    ∃ a : F.hypersurface ⟶ G.hypersurface,
      ∀ t (ht : t ∈ s), basicMap F t ≫ a = mapOut (φ t ht) := by
  let U := cover F s hs
  let m : ∀ i, U.X i ⟶ G.hypersurface := fun i => mapOut (φ i.val i.property)
  have hm (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ m i =
      pullback.snd (U.f i) (U.f j) ≫ m j :=
    h.commute i.val i.property j.val j.property _ _ pullback.condition
  exact ⟨U.glueMorphisms m hm,fun t ht => U.ι_glueMorphisms m hm ⟨t,ht⟩⟩

theorem mapOut_projection {t : A} (ψ : localIso F G t) :
    mapOut ψ ≫ projection G = basicMap F t ≫ projection F := by
  have hw : ψ.hom.left ≫ projection (model G t) = projection (model F t) := Over.w ψ.hom
  change (ψ.hom.left ≫ transport G (model G t) (invert t) rfl) ≫ projection G =
    transport F (model F t) (invert t) rfl ≫ projection F
  rw [Category.assoc,transport_projection,transport_projection,← Category.assoc,hw]

theorem projection_of_local (hs : Ideal.span (s : Set A) = ⊤)
    (a : F.hypersurface ⟶ G.hypersurface)
    (ha : ∀ t (ht : t ∈ s), basicMap F t ≫ a = mapOut (φ t ht)) :
    a ≫ projection G = projection F := by
  apply (cover F s hs).hom_ext
  intro i
  rw [← Category.assoc]
  exact (congrArg (· ≫ projection G) (ha i.val i.property)).trans
    (mapOut_projection (φ i.val i.property))

theorem cancel_of_local (hs : Ideal.span (s : Set A) = ⊤)
    (a : F.hypersurface ⟶ G.hypersurface) (b : G.hypersurface ⟶ F.hypersurface)
    (ha : ∀ t (ht : t ∈ s), basicMap F t ≫ a = mapOut (φ t ht))
    (hb : ∀ t (ht : t ∈ s), basicMap G t ≫ b = mapOut (φ t ht).symm) :
    a ≫ b = 𝟙 _ := by
  apply (cover F s hs).hom_ext
  intro i
  let t := i.val
  let ψ := φ t i.property
  have hid : ψ.hom.left ≫ ψ.inv.left = 𝟙 _ := by rw [← Over.comp_left,ψ.hom_inv_id]; rfl
  change basicMap F t ≫ a ≫ b = basicMap F t ≫ 𝟙 _
  rw [← Category.assoc,ha t i.property,Category.comp_id]
  change (ψ.hom.left ≫ basicMap G t) ≫ b = _
  rw [Category.assoc,hb t i.property]
  change ψ.hom.left ≫ ψ.inv.left ≫ basicMap F t = _
  rw [← Category.assoc,hid,Category.id_comp]

end Neighborhood
end NcCubic.Paper.Moving
