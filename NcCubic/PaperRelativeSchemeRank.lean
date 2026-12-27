/- The rank conditions are invariant on all presentation arrows,
including arrows between nonclosed points. -/
module
public import NcCubic.PaperRelativeSchemeAtlas
public import NcCubic.PaperRelativeRankDomain

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeAction Family RelativeGroup
open JacobiEquations Relative
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] (hN : 0 < N) {T : Over Base} (d : ℕ)

def bounded (hN : 0 < N) (d : ℕ) : Set (Total hN).left :=
  (Subtype.val ∘ space hN) ⁻¹' rankLE N d

theorem in_bounded_iff [IsAffine T.left] [IsDomain (Global T)] (x : T ⟶ Total hN) :
    Set.range x.left ⊆ bounded hN d ↔ Bound (valuePair N T (x ≫ totalInc hN)).val.2 d := by
  let f := hom (PairRing N) T (x ≫ totalInc hN)
  have he : Set.range x.left ⊆ bounded hN d ↔ Set.range (x ≫ totalInc hN).left ⊆
      ambient N ⁻¹' rankLE N d := by
    exact ⟨fun h _ ⟨t,ht⟩ => ht ▸ h ⟨t,rfl⟩,fun h _ ⟨t,ht⟩ => ht ▸ h ⟨t,rfl⟩⟩
  rw [he,range_eq]
  let q := Ideal.Quotient.mk (equations N)
  let y := pairPoints N _ f
  have hs (p : Ambient N) : f (q p) = evaluate y.val.1.val y.val.2 p :=
    (DFunLike.congr_fun (pairPoints_spec f) _).symm
  change Set.range (PrimeSpectrum.comap f.toRingHom) ⊆ _ ↔ Bound y.val.2 d
  rw [bound_iff y.val.1.val]
  constructor
  · intro h a b c
    rw [← hs]
    exact h ⟨⟨⊥,inferInstance⟩,rfl⟩ ⟨a,b,c,rfl⟩
  · rintro hy _ ⟨p,rfl⟩ _ ⟨a,b,c,rfl⟩
    change f (q (minors a b c)) ∈ p.asIdeal
    rw [hs,hy]
    exact p.asIdeal.zero_mem

theorem bounded_act [IsAffine T.left] [IsDomain (Global T)]
    (g : T ⟶ object N) (x : T ⟶ Total hN) (hx : Set.range x.left ⊆ bounded hN d) :
    Set.range ((pairAction hN).act g x).left ⊆ bounded hN d := by
  rw [in_bounded_iff,pairAction_inc,value_pair_act,Couple.smul_snd]
  exact ((in_bounded_iff hN d x).mp hx).domain _

theorem bounded_arrows (z : (pairPresentation hN).arrows.left)
    (h : (pairPresentation hN).source.left z ∈ bounded hN d) :
    (pairPresentation hN).target.left z ∈ bounded hN d := by
  have := residue_affine z
  have := residue_domain z
  let f := atResidue (pairPresentation hN).arrows z
  have hs : Set.range (f ≫ (pairPresentation hN).source).left ⊆ bounded hN d := by
    erw [range_residue,Set.singleton_subset_iff]
    exact h
  erw [← Set.singleton_subset_iff,← range_residue]
  change Set.range (f ≫ (pairAction hN).target).left ⊆ bounded hN d
  erw [PointAction.target_apply]
  exact bounded_act hN d _ _ hs

end NcCubic.Paper.RelativeScheme
