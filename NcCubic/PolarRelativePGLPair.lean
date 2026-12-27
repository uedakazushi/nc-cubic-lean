/- The stabilizer of a pair is a closed subscheme of the stabilizer
of its cubic. In particular it is finite étale, also when the fibre
of the Jacobi scheme is nonreduced. -/
module
public import NcCubic.PolarRelativePGLStabilizer

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}

variable (x : pt ⟶ Poisson F)

abbrev specifiedPair : pt ⟶ Pairs (n+1) := x ≫ inclusion F hN ≫ pairMap hN

theorem specifiedPair_forget :
    specifiedPair F hN x ≫ forgetPairs (n+1) = point F hN ≫ baseMap hN := by
  rw [specifiedPair,Category.assoc,Category.assoc,RelativePGL.forget_eq,← Category.assoc (inclusion F hN),
    inclusion_projection,← Category.assoc,← Category.assoc,RelativeFibre.unique
      (x ≫ toPoint _) (𝟙 pt),Category.id_comp]

def pairOrbit : RelativePGL.object (n+1) ⟶ Pairs (n+1) :=
  (projectivePairAction hN).act (𝟙 _) (toPoint _ ≫ specifiedPair F hN x)

theorem pairOrbit_forget :
    pairOrbit F hN x ≫ forgetPairs (n+1) = orbit F hN := by
  rw [pairOrbit,projective_forget,Category.assoc,specifiedPair_forget]
  rfl

abbrev PairStabilizer := pullback (embedding F ≫ pairOrbit F hN x) (specifiedPair F hN x)
abbrev subgroup : PairStabilizer F hN x ⟶ AutScheme F := pullback.fst _ _

theorem pair_stabilizer_square :
    IsPullback (subgroup F hN x ≫ embedding F) (toPoint _) (pairOrbit F hN x)
      (specifiedPair F hN x) := by
  have := embedding_mono F
  apply IsPullback.mk'
  · rw [Category.assoc,subgroup,pullback.condition,
      RelativeFibre.unique (pullback.snd _ _) (toPoint _)]
  · intro D u v e _
    rw [← Category.assoc,← Category.assoc] at e
    exact pullback.hom_ext ((cancel_mono (embedding F)).mp e) (RelativeFibre.unique _ _)
  intro T g z e
  have h := congrArg (· ≫ forgetPairs (n+1)) e
  rw [Category.assoc,Category.assoc,pairOrbit_forget,specifiedPair_forget] at h
  obtain ⟨u,hu⟩ := (orbit_iff F hN g z).mp h
  have hv : u ≫ embedding F ≫ pairOrbit F hN x = z ≫ specifiedPair F hN x :=
    by rw [← Category.assoc,hu,e]
  exact ⟨pullback.lift u z hv,by rw [subgroup,← Category.assoc,pullback.lift_fst,hu],
    RelativeFibre.unique _ _⟩

theorem pair_scheme_stabilizer :
    IsPullback (subgroup F hN x ≫ embedding F).left (PairStabilizer F hN x).hom
      (pairOrbit F hN x).left (specifiedPair F hN x).left :=
  (pair_stabilizer_square F hN x).map (Over.forget Base)

theorem subgroup_closed : IsClosedImmersion (subgroup F hN x).left := by
  have h : IsClosedImmersion (specifiedPair F hN x).left :=
    isClosedImmersion_of_comp_eq_id (Pairs (n+1)).hom _ (Over.w (specifiedPair F hN x))
  have hp := (IsPullback.of_hasPullback (embedding F ≫ pairOrbit F hN x)
    (specifiedPair F hN x)).map (Over.forget Base)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp.flip h

theorem pair_finite_etale :
    IsFinite (PairStabilizer F hN x).hom ∧ Etale (PairStabilizer F hN x).hom := by
  obtain ⟨hf,he⟩ := finite_etale F
  have := subgroup_closed F hN x
  rw [← Over.w (subgroup F hN x)]
  have : FormallyUnramified ((subgroup F hN x).left ≫ (AutScheme F).hom) :=
    MorphismProperty.comp_mem (@FormallyUnramified) _ _ (by infer_instance) (by infer_instance)
  exact ⟨inferInstance,Etale.of_formallyUnramified_of_flat _⟩

end Projective
end NcCubic.Paper.RelativeFibre
