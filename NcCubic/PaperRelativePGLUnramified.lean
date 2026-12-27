/- The projective source-target relation is formally unramified.
Its pullback along the cover of frames is the weighted relation by
full faithfulness. Local sections give descent in the Zariski topology. -/
module
public import NcCubic.PaperRelativePGLSquare
public import NcCubic.PaperRelativeSchemeUnramified

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

theorem Splits.endpoints {U V : Over Base} {p : U ⟶ V} (h : Splits p) :
    Splits (RelativeFibre.both p) := by
  intro T z t
  obtain ⟨W,ht,x,y,hx,hy⟩ := h.both h (z ≫ fst V V) (z ≫ snd V V) t
  refine ⟨W,ht,CartesianMonoidalCategory.lift x y,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,RelativeFibre.both,lift_fst,lift_fst_assoc,hx,Category.assoc]
  · rw [Category.assoc,RelativeFibre.both,lift_snd,lift_snd_assoc,hy,Category.assoc]

theorem Splits.unramified {A B U V : Over Base} {f : A ⟶ B} {r : A ⟶ U} {s : B ⟶ V}
    {p : U ⟶ V} (hp : Splits p) (h : IsPullback f r s p)
    (hr : FormallyUnramified r.left) : FormallyUnramified s.left := by
  have sq : IsPullback f.left r.left s.left p.left := h.map (Over.forget Base)
  choose W hw k hk using hp V (𝟙 _)
  have he : ⨆ t, W t = ⊤ := by
    ext t
    exact iff_of_true (TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hw t⟩) trivial
  have : IsZariskiLocalAtTarget (@FormallyUnramified : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FormallyUnramified)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top W he
  intro t
  have ht : (k t).left ≫ p.left = (W t).ι := by
    rw [← Over.comp_left,hk,Category.comp_id]
    rfl
  let q := s.left ∣_ W t
  let i := (s.left ⁻¹ᵁ W t).ι
  have e : i ≫ s.left = (q ≫ (k t).left) ≫ p.left := by
    rw [Category.assoc q,ht]
    exact (morphismRestrict_ι s.left (W t)).symm
  obtain ⟨j,hj,hj'⟩ := sq.exists_lift i _ e
  have hv : IsPullback j q r.left (k t).left := by
    apply IsPullback.of_right _ hj' sq
    rw [hj,ht]
    exact (isPullback_morphismRestrict _ _).flip
  exact MorphismProperty.of_isPullback (P := @FormallyUnramified) hv hr

variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}

theorem Framing.unramified (D : Framing a p)
    (h : FormallyUnramified (sourceTarget a.groupoid).left) :
    FormallyUnramified (sourceTarget D.action.groupoid).left :=
  D.splits.endpoints.unramified D.fullyFaithful h

theorem cubic_unramified (hN : 0 < N) :
    FormallyUnramified (sourceTarget (projectiveAction hN).groupoid).left :=
  (baseFraming hN).unramified (RelativeScheme.cubic_unramified hN)

theorem pair_unramified (hN : 0 < N) :
    FormallyUnramified (sourceTarget (projectivePairAction hN).groupoid).left :=
  (pairFraming hN).unramified (RelativeScheme.pair_unramified hN)

theorem forget_pullback (hN : 0 < N) :
    IsPullback (forgetProjective hN).hom.mapArrows.left
      (projectivePairAction hN).groupoid.source.left
      (projectiveAction hN).groupoid.source.left (forgetPairs N).left :=
  same_pullback (forgetProjective hN) rfl

end NcCubic.Paper.RelativePGL
