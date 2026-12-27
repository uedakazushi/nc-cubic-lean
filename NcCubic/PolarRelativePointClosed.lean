/- The closed subgroup defined by the scheme-theoretic
orbit fibre agrees with the group scheme underlying inertia. -/
module
public import NcCubic.PolarRelativePointPair

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] autGrp ptGrp

namespace Projective
open Geometric
open ProjectiveAut (Poisson)
variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 0 < n+1)
    (x : pt ⟶ Poisson F) {D : Over Base}

theorem to_pair_iff (g : D ⟶ AutScheme F) :
    (∃ z : D ⟶ pairAt F hN x, z ≫ pairAut F hN x = g) ↔
    g ≫ embedding F ≫ pairOrbit F hN x = toPoint D ≫ specifiedPair F hN x := by
  rw [exists_pairAut,← Category.assoc g (embedding F) (pairOrbit F hN x),
    pairOrbit,PointAction.natural (projectivePairAction hN) (g ≫ embedding F) (𝟙 _) _,
    Category.comp_id,← Category.assoc (g ≫ embedding F),
    unique ((g ≫ embedding F) ≫ toPoint _) (toPoint D)]

def toPair : pairAt F hN x ⟶ PairStabilizer F hN x :=
  pullback.lift (pairAut F hN x) (toPoint _) ((to_pair_iff F hN x _).mp ⟨𝟙 _,Category.id_comp _⟩)

theorem toPair_comp : toPair F hN x ≫ subgroup F hN x = pairAut F hN x :=
  pullback.lift_fst _ _ _

theorem fromPair_exists :
    ∃ z : PairStabilizer F hN x ⟶ pairAt F hN x, z ≫ pairAut F hN x = subgroup F hN x := by
  rw [to_pair_iff,subgroup,pullback.condition,unique (pullback.snd _ _) (toPoint _)]

def pairIso : pairAt F hN x ≅ PairStabilizer F hN x where
  hom := toPair F hN x
  inv := (fromPair_exists F hN x).choose
  hom_inv_id := by
    apply (cancel_mono (pairAut F hN x)).mp
    rw [Category.assoc,(fromPair_exists F hN x).choose_spec,toPair_comp,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ subgroup F hN x = 𝟙 _ ≫ subgroup F hN x
      rw [Category.assoc,toPair_comp,(fromPair_exists F hN x).choose_spec,Category.id_comp]
    exact unique _ _

theorem pair_closed : IsClosedImmersion (pairAut F hN x).left := by
  have h : IsIso (toPair F hN x).left :=
    inferInstanceAs (IsIso ((Over.forget Base).map (pairIso F hN x).hom))
  have := subgroup_closed F hN x
  rw [← toPair_comp,Over.comp_left]
  infer_instance

theorem pair_etale :
    IsFinite (pairAt F hN x).hom ∧ Etale (pairAt F hN x).hom := by
  have h : IsIso (toPair F hN x).left :=
    inferInstanceAs (IsIso ((Over.forget Base).map (pairIso F hN x).hom))
  obtain ⟨hf,he⟩ := pair_finite_etale F hN x
  rw [← Over.w (toPair F hN x)]
  exact ⟨inferInstance,inferInstance⟩

end Projective
end NcCubic.Paper.RelativeFibre
