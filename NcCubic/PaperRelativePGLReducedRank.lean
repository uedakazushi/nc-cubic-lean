/- The two action groupoids on each reduced rank stratum.
Their comparison is a change of frame in the cubic line. -/
module
public import NcCubic.PaperRelativePGLReducedStratum
public import NcCubic.PaperRelativePGLReducedChart
public import NcCubic.PaperRelativePGLReducedComparison
public import NcCubic.PaperRelativePGLChart

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open RelativeFibre
variable {N : ℕ} [NeZero N] (hN : 0 < N) (i : Index N)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem stable (h3 : 3 ≤ N) : Stable (rankPiece hN i) (projectivePairAction hN) := by
  let G := (projectivePairAction hN).groupoid
  have := source_dimension hN (projectivePairAction hN)
  have hs : Smooth G.source.left := SmoothOfRelativeDimension.smooth (N^2 - 1) _
  have hc : Chart G (proj G) := ⟨continuous_proj G,open_proj G hs,surjective_proj G,proj_eq G⟩
  exact stable_of_saturated _ hc (chart_stratum hN _ hc h3 i).2.2.1

variable (h3 : 3 ≤ N)
abbrev pglAction : PointAction (object N) (projective hN i) :=
  action _ (rankPiece_locallyClosed hN i) _ (smooth_hom hN) (stable hN i h3)
abbrev pglInclusion :=
  embedding _ (rankPiece_locallyClosed hN i) _ (smooth_hom hN) (stable hN i h3)
abbrev weightedAction : PointAction (RelativeGroup.object N) (framed hN i) :=
  changed _ (rankPiece_locallyClosed hN i) (stable hN i h3) (pairFraming hN).comparison
    (RelativeGroup.smooth_hom hN)
abbrev weightedInclusion :=
  changedInclusion _ (rankPiece_locallyClosed hN i) (stable hN i h3) (pairFraming hN).comparison
    (RelativeGroup.smooth_hom hN)
abbrev compare : PointAction.Map (weightedAction hN i h3) (pglAction hN i h3) :=
  comparison _ (rankPiece_locallyClosed hN i) (smooth_hom hN) (stable hN i h3)
    (pairFraming hN).comparison (RelativeGroup.smooth_hom hN)

theorem projective_full : FullyFaithful (pglInclusion hN i h3).hom :=
  full _ _ _ _
theorem weighted_full : FullyFaithful (weightedInclusion hN i h3).hom :=
  full _ _ _ _

theorem projective_source : SourceCartesian (pglInclusion hN i h3).hom :=
  same_pullback (pglInclusion hN i h3) rfl
theorem weighted_source : SourceCartesian (weightedInclusion hN i h3).hom :=
  same_pullback (weightedInclusion hN i h3) rfl

theorem presentations : Cartesian (compare hN i h3).hom (weightedInclusion hN i h3).hom
    (pglInclusion hN i h3).hom (pairFraming hN).comparison.hom := by
  exact natural_square (compare hN i h3) (weightedInclusion hN i h3) (pglInclusion hN i h3)
    (pairFraming hN).comparison rfl rfl rfl (frame_square_left hN i).flip

theorem frame_splits : Splits (frameMap hN i) := by
  intro T x t
  obtain ⟨U,ht,z,hz⟩ := (pairFraming hN).splits T (x ≫ inclusion hN i) t
  obtain ⟨u,-,hu⟩ := (frame_square hN i).exists_lift z (inc U ≫ x)
    (by rw [Category.assoc,hz])
  exact ⟨U,ht,u,hu⟩

theorem comparison_full : FullyFaithful (compare hN i h3).hom := by
  apply full_of_unique_lifts
  · intro T g x y he
    have ec := congrArg (· ≫ inclusion hN i) he
    change (pglAction hN i h3).act g (x ≫ frameMap hN i) ≫ inclusion hN i =
      (y ≫ frameMap hN i) ≫ inclusion hN i at ec
    rw [equivariance,Category.assoc,Category.assoc,
      ← (frame_square hN i).w,← Category.assoc,← Category.assoc] at ec
    obtain ⟨k,hk,ha⟩ := (pairFraming hN).full _ _ _ ec
    refine ⟨k,hk,(cancel_mono (framedIncl hN i)).mp ?_⟩
    exact (equivariance _ _ _ _ k x).trans ha
  · intro T g k x he hx
    have ec := congrArg (· ≫ framedIncl hN i) hx
    have hue (l : T ⟶ RelativeGroup.object N) :
        (weightedAction hN i h3).act l x ≫ framedIncl hN i =
          (pairAction hN).act l (x ≫ framedIncl hN i) :=
      equivariance _ _ _ _ l x
    rw [hue,hue] at ec
    exact (pairFraming hN).unique he ec

end NcCubic.Paper.RelativePGL.Stratum
