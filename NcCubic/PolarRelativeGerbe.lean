/- The fixed quotient over the residual gerbe. The gerbe and the fixed
presentation are full subgroupoids, with cartesian squares both for
objects and for arrows. -/
module
public import NcCubic.PolarRelativeGerbeMaps
public import NcCubic.PolarRelativeFull
public import NcCubic.PolarRelativeDiscrete

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory Stacks.Groupoids
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}
attribute [local instance] autGrp

theorem gerbe_full : FullyFaithful (gerbeToCubic F hN).hom := by
  refine full_of_lifts (gerbeToCubic F hN) (inferInstanceAs (Mono (stabilizerMap F))) ?_
  intro T g x y e
  change (RelativeScheme.action hN).act g (x ≫ point F hN) = y ≫ point F hN at e
  rw [unique y x] at e
  obtain ⟨k,hk⟩ := (fixes_iff F hN g x).mp e
  exact ⟨k,hk,unique _ _⟩

theorem fixed_full : FullyFaithful (fixedToPair F hN).hom := by
  refine full_of_lifts (fixedToPair F hN) (inferInstanceAs (Mono (stabilizerMap F))) ?_
  intro T g x y e
  change (pairAction hN).act g (x ≫ inclusion F hN) = y ≫ inclusion F hN at e
  have he := congrArg (· ≫ RelativeScheme.projection hN) e
  rw [projection_act,Category.assoc,Category.assoc,inclusion_projection,
    ← Category.assoc,← Category.assoc,unique (y ≫ toPoint _) (x ≫ toPoint _)] at he
  obtain ⟨k,hk⟩ := (fixes_iff F hN g _).mp he
  refine ⟨k,hk,(cancel_mono (inclusion F hN)).mp ?_⟩
  rw [equivariant,hk,e]

theorem gerbe_cartesian :
    Cartesian (fixedToPair F hN).hom (fixedToGerbe F hN).hom (RelativeScheme.forget hN).hom
      (gerbeToCubic F hN).hom :=
  natural_square (fixedToPair F hN) (fixedToGerbe F hN) (RelativeScheme.forget hN)
    (gerbeToCubic F hN) rfl rfl rfl (scheme_fibre F hN)

theorem presentation_cartesian :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (pairPresentation hN))
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (RelativeScheme.forget hN).hom (gerbeToCubic F hN).hom ∧
      FullyFaithful i ∧ SourceCartesian p := by
  rw [fixed_groupoid]
  exact ⟨_,_,gerbe_cartesian F hN,fixed_full F hN,gerbe_source F hN⟩

end NcCubic.Paper.RelativeFibre
