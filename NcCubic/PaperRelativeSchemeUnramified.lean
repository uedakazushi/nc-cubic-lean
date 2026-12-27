/- The source-target relations for both presentations are
formally unramified. The argument tests arbitrary affine
square-zero thickenings. -/
module
public import NcCubic.PaperRelativeSchemeCriterion
public import NcCubic.PaperRelativeActionInfinitesimal
public import NcCubic.PaperRelativeSchemePresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory SchemeOrbit
open ProjectiveAut RelativeAction RelativeGroup Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {T D U : Over Base} (hN : 0 < N)

theorem equal_action [IsAffine T.left] (f : D ⟶ T) (hf : SquareZero (pull f).toRingHom)
    (g k : T ⟶ object N) (x : T ⟶ BaseSpace hN) (he : f ≫ g = f ≫ k)
    (h : (action hN).act g x = (action hN).act k x) : g = k := by
  apply (value N T).injective
  have hs : SmoothGradient (valueCubic N T (x ≫ baseInc hN)).val :=
    (smooth_iff hN _).mp ((through_iff _ _).mp ⟨x,rfl⟩)
  apply infinitesimal_unique (pull f) hf _ hs
  · rw [← value_comp,← value_comp,he]
  · rw [← value_cubic_act,← value_cubic_act,← action_inc,← action_inc,h]

def sourceTarget (G : Stacks.Groupoids.GroupoidScheme Base) := lift G.source G.target

theorem unramified_relation (a : PointAction (object N) U)
    (p : U ⟶ BaseSpace hN) (hp : ∀ {T : Over Base} (g : T ⟶ object N) (x : T ⟶ U),
      a.act g x ≫ p = (action hN).act g (x ≫ p)) :
    FormallyUnramified (sourceTarget a.groupoid).left := by
  apply unramified_of_unique
  intro T D _ f hf x y hxy he
  change T ⟶ object N ⊗ U at x y
  change f ≫ x = f ≫ y at hxy
  change x ≫ lift (snd (object N) U) a.target = y ≫ lift (snd (object N) U) a.target at he
  have hc := congrArg (fun q : T ⟶ U ⊗ U => q ≫ fst U U) he
  have ht := congrArg (fun q : T ⟶ U ⊗ U => q ≫ snd U U) he
  simp only [Category.assoc,lift_fst] at hc
  simp only [Category.assoc,lift_snd,PointAction.target_apply,hc] at ht
  apply CartesianMonoidalCategory.hom_ext
  · apply equal_action hN f hf _ _ ((y ≫ snd _ _) ≫ p)
    · rw [← Category.assoc,← Category.assoc,hxy]
    · rw [← hp,← hp,ht]
  · exact hc

theorem cubic_unramified (hN : 0 < N) :
    FormallyUnramified (sourceTarget (cubicPresentation hN)).left :=
  unramified_relation hN (action hN) (𝟙 _) (fun _ _ => by simp)

theorem pair_unramified (hN : 0 < N) :
    FormallyUnramified (sourceTarget (pairPresentation hN)).left :=
  unramified_relation hN (pairAction hN) (projection hN) (fun g x => projection_act hN g x)

end NcCubic.Paper.RelativeScheme
