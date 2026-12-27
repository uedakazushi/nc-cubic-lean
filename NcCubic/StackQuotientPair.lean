/- Absolute unramifiedness of the arrow pair. Its factorization
through the fibre product over the base has monic second map. -/
module
public import NcCubic.StackQuotientOrbit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory Stacks.Groupoids
open scoped CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {S : Scheme.{0}} (U : Over S)

def toAbs : (U ⊗ U).left ⟶ pullback (terminal.from U.left) (terminal.from U.left) :=
  pullback.lift (fst U U).left (snd U U).left (terminal.hom_ext _ _)

theorem mono_toAbs : Mono (toAbs U) := by
  constructor
  intro W f g he
  have h₁ : f ≫ (fst U U).left = g ≫ (fst U U).left := by
    simpa only [Category.assoc,toAbs,pullback.lift_fst] using
      congrArg (fun x => x ≫ pullback.fst (terminal.from U.left) (terminal.from U.left)) he
  have h₂ : f ≫ (snd U U).left = g ≫ (snd U U).left := by
    simpa only [Category.assoc,toAbs,pullback.lift_snd] using
      congrArg (fun x => x ≫ pullback.snd (terminal.from U.left) (terminal.from U.left)) he
  let T := Over.mk (f ≫ (U ⊗ U).hom)
  let a : T ⟶ U ⊗ U := Over.homMk f rfl
  have hg : g ≫ (U ⊗ U).hom = T.hom := by
    change _ = f ≫ _
    rw [← Over.w (fst U U), ← Category.assoc, ← Category.assoc, h₁]
  let b : T ⟶ U ⊗ U := Over.homMk g hg
  have h : a = b := CartesianMonoidalCategory.hom_ext a b (Over.OverMorphism.ext h₁)
    (Over.OverMorphism.ext h₂)
  exact congrArg (fun k : T ⟶ U ⊗ U => k.left) h

variable (G : GroupoidScheme S)
def pair := lift G.source G.target
def absolutePair := pullback.lift G.source.left G.target.left (terminal.hom_ext _ _ :
  G.source.left ≫ terminal.from G.objects.left = G.target.left ≫ terminal.from G.objects.left)

theorem pair_comp : (pair G).left ≫ toAbs G.objects = absolutePair G := by
  apply pullback.hom_ext
  · rw [Category.assoc,toAbs,pullback.lift_fst,← Over.comp_left,pair,lift_fst,
      absolutePair,pullback.lift_fst]
  · rw [Category.assoc,toAbs,pullback.lift_snd,← Over.comp_left,pair,lift_snd,
      absolutePair,pullback.lift_snd]

theorem absolute_unramified (hs : Smooth G.source.left)
    (hu : FormallyUnramified (pair G).left) : Unramified (absolutePair G) := by
  apply (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
  constructor
  · have : LocallyOfFiniteType (absolutePair G ≫ pullback.fst _ _) := by
      rw [absolutePair,pullback.lift_fst]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (pullback.fst _ _)
  · rw [← pair_comp]
    have := mono_toAbs G.objects
    exact MorphismProperty.comp_mem (@FormallyUnramified) _ (toAbs G.objects) hu
      (inferInstanceAs (FormallyUnramified (toAbs G.objects)))

end NcCubic.Paper.StackQuotient
