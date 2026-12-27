/- Points on the slice mapping to the same point of the stack have
equidimensional local rings. This rules out nontrivial specializations
inside a fibre without assuming the quotient is a scheme. -/
module
public import NcCubic.StackQuotientSliceSwap
public import NcCubic.StackQuotientSliceFinite
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.GenericPointsAndDimension
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Dim
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
    {D Z : Over S} {a : D ⟶ G.arrows} {b : D ⟶ Z} {i : Z ⟶ G.objects}
    (h : IsPullback a b G.source i)
    {Y : Type*} [TopologicalSpace Y] {q : G.objects.left → Y} (hq : Chart G q)
include h hq

theorem slice_stalk (hf : Etale (a ≫ G.target).left)
    {x y : Z.left} (he : q (i.left x) = q (i.left y)) :
    ringKrullDim (Z.left.presheaf.stalk x) = ringKrullDim (Z.left.presheaf.stalk y) := by
  obtain ⟨d,rfl,hd⟩ := (slice_fibres h hq x _).mp he
  let p := pullback.fst (a ≫ G.target) i
  let r := pullback.snd (a ≫ G.target) i
  have k : IsPullback p r (a ≫ G.target) i := IsPullback.of_hasPullback _ _
  have hp : IsPullback p.left r.left (a ≫ G.target).left i.left := k.map (Over.forget S)
  obtain ⟨w,hw,rfl⟩ := Scheme.exists_preimage_of_isPullback hp d y hd
  obtain ⟨hs,ht⟩ := projections h k hf
  rw [← hw,← Scheme.Hom.comp_apply,← Over.comp_left,
    ← ringKrullDim_stalk_eq_of_etale (p ≫ b).left w,
    ringKrullDim_stalk_eq_of_etale r.left w]

theorem slice_injOn_specializes [IsLocallyNoetherian Z.left] (hf : Etale (a ≫ G.target).left)
    ⦃x y : Z.left⦄ (hs : x ⤳ y) (he : (q ∘ i.left) x = (q ∘ i.left) y) : x = y :=
  (eq_of_specializes_of_ringKrullDim_stalk_eq _ hs (slice_stalk h hq hf he).symm).symm

theorem slice_dim_locallyClosed [QuasiSeparatedSpace G.objects.left] [IsLocallyNoetherian Z.left]
    [QuasiSober Y] (hs : QuasiCompact G.source.left)
    (hf : Etale (a ≫ G.target).left) (he : Surjective (a ≫ G.target).left)
    {T : Set Y} (ht : IsLocallyClosed T) :
    topologicalKrullDim ((q ∘ i.left) ⁻¹' T) = topologicalKrullDim T :=
  dim_preimage_locallyClosed (hq.continuous.comp i.left.continuous) (open_slice h hq hf)
    (onto_slice h hq he) (slice_finite h hq hs hf) (slice_injOn_specializes h hq hf) ht

theorem slice_dim [QuasiSeparatedSpace G.objects.left] [IsLocallyNoetherian Z.left]
    [QuasiSober Y] (hs : QuasiCompact G.source.left)
    (hf : Etale (a ≫ G.target).left) (he : Surjective (a ≫ G.target).left)
    {T : Set Y} (ht : IsClosed T) :
    topologicalKrullDim ((q ∘ i.left) ⁻¹' T) = topologicalKrullDim T :=
  slice_dim_locallyClosed h hq hs hf he ht.isLocallyClosed

end NcCubic.Paper.StackQuotient.Dim
