/- The schematic stabilizer of the specified object is finite étale.
The square is verified on all complex test schemes. -/
module
public import NcCubic.PolarRelativeSections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}

def orbitMap : object (n + 1) ⟶ BaseSpace hN :=
  (RelativeScheme.action hN).act (𝟙 _) (toPoint _ ≫ point F hN)

theorem orbitMap_apply (x : T ⟶ object (n + 1)) :
    x ≫ orbitMap F hN =
      (RelativeScheme.action hN).act x (toPoint T ≫ point F hN) := by
  rw [orbitMap,PointAction.natural,Category.comp_id,← Category.assoc,
    unique (x ≫ toPoint _) (toPoint T)]

theorem fixes_iff (x : T ⟶ object (n + 1)) (z : T ⟶ pt) :
    (RelativeScheme.action hN).act x (z ≫ point F hN) = z ≫ point F hN ↔
      ∃ g : T ⟶ AutScheme F, g ≫ stabilizerMap F = x := by
  rw [← cancel_mono (baseInc hN),action_inc,point_comp,
    ← (valueCubic (n + 1) T).injective.eq_iff,value_cubic_act,value_constant,stabilizer_range]

theorem orbitMap_iff (x : T ⟶ object (n + 1)) (z : T ⟶ pt) :
    x ≫ orbitMap F hN = z ≫ point F hN ↔
      ∃ g : T ⟶ AutScheme F, g ≫ stabilizerMap F = x := by
  rw [orbitMap_apply,unique (toPoint T) z,fixes_iff]

theorem stabilizer_square :
    IsPullback (stabilizerMap F) (toPoint _) (orbitMap F hN) (point F hN) := by
  apply IsPullback.mk' ((orbitMap_iff F hN _ _).mpr ⟨𝟙 _,Category.id_comp _⟩)
  · exact fun _ _ _ e _ => (cancel_mono (stabilizerMap F)).mp e
  intro T x z e
  obtain ⟨g,hg⟩ := (orbitMap_iff F hN x z).mp e
  exact ⟨g,hg,unique _ _⟩

theorem scheme_stabilizer :
    IsPullback (stabilizerMap F).left (AutScheme F).hom (orbitMap F hN).left (point F hN).left :=
  (stabilizer_square F hN).map (Over.forget Base)

theorem finite_etale : IsFinite (AutScheme F).hom ∧ Etale (AutScheme F).hom :=
  let := ProjectiveAut.finite_group F (Nat.succ_pos n)
  ⟨SchemeOrbit.finite _,SchemeOrbit.etale _⟩

end NcCubic.Paper.RelativeFibre
