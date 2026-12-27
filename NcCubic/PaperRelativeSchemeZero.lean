/- The zero tensor is invariant on all points of the pair
presentation, including nonclosed points. -/
module
public import NcCubic.PaperRelativeSchemeSpace
public import NcCubic.PaperRelativeSchemePresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeAction Family RelativeGroup
open JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] (hN : 0 < N) {T : Over Base}

def zero (hN : 0 < N) : Set (Total hN).left :=
  (Subtype.val ∘ space hN) ⁻¹' Relative.zeroLocus N

theorem residue_domain (t : T.left) : IsDomain (Global (residue T t)) :=
  MulEquiv.isDomain (T.left.residueField t)
    (Scheme.ΓSpecIso (T.left.residueField t)).commRingCatIsoToRingEquiv.toMulEquiv

theorem in_zero_iff [IsAffine T.left] [IsDomain (Global T)] (x : T ⟶ Total hN) :
    Set.range x.left ⊆ zero hN ↔ (valuePair N T (x ≫ totalInc hN)).val.2 = 0 := by
  let f := hom (PairRing N) T (x ≫ totalInc hN)
  have he : Set.range x.left ⊆ zero hN ↔ Set.range (x ≫ totalInc hN).left ⊆
      ambient N ⁻¹' Relative.zeroLocus N := by
    exact ⟨fun h _ ⟨t,ht⟩ => ht ▸ h ⟨t,rfl⟩,fun h _ ⟨t,ht⟩ => ht ▸ h ⟨t,rfl⟩⟩
  rw [he,range_eq]
  let q := Ideal.Quotient.mk (Relative.equations N)
  let y := pairPoints N _ f
  have hs (s : Variables N) : f (q (MvPolynomial.X s)) =
      (basis N (Global T)).equivFun y.val.2 s := by
    rw [← Relative.evaluate_X y.val.1.val]
    exact (DFunLike.congr_fun (pairPoints_spec f) _).symm
  change Set.range (PrimeSpectrum.comap f.toRingHom) ⊆ _ ↔ y.val.2 = 0
  constructor
  · intro h
    apply (basis N (Global T)).equivFun.injective
    funext s
    rw [map_zero,Pi.zero_apply,← hs]
    exact h ⟨⟨⊥,inferInstance⟩,rfl⟩ (Set.mem_range_self s)
  · rintro hy _ ⟨p,rfl⟩ _ ⟨s,rfl⟩
    change f (q (MvPolynomial.X s)) ∈ p.asIdeal
    rw [hs,hy,map_zero,Pi.zero_apply]
    exact p.asIdeal.zero_mem

theorem zero_act [IsAffine T.left] [IsDomain (Global T)] [IsLocalRing (Global T)]
    (g : T ⟶ object N) (x : T ⟶ Total hN) (hx : Set.range x.left ⊆ zero hN) :
    Set.range ((pairAction hN).act g x).left ⊆ zero hN := by
  rw [in_zero_iff,pairAction_inc,value_pair_act]
  obtain ⟨k,hk⟩ := Point.lift (value N T g)
  rw [← hk,Couple.change,(in_zero_iff hN x).mp hx,Change.tensor,map_zero,smul_zero]

theorem zero_arrows (z : (pairPresentation hN).arrows.left)
    (h : (pairPresentation hN).source.left z ∈ zero hN) :
    (pairPresentation hN).target.left z ∈ zero hN := by
  have := residue_affine z
  have := residue_domain z
  have := residue_local z
  let f := atResidue (pairPresentation hN).arrows z
  have hs : Set.range (f ≫ (pairPresentation hN).source).left ⊆ zero hN := by
    erw [range_residue,Set.singleton_subset_iff]
    exact h
  erw [← Set.singleton_subset_iff,← range_residue]
  change Set.range (f ≫ (pairAction hN).target).left ⊆ zero hN
  erw [PointAction.target_apply]
  exact zero_act hN _ _ hs

end NcCubic.Paper.RelativeScheme
