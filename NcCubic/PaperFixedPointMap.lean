/- The inclusion of the full fibre over the cubic class, with its
map of atlases and continuity. The object map is specified even
after replacing the action groupoid by the isomorphic presentation. -/
module
public import NcCubic.PolarRelativePGLPoints
public import NcCubic.PaperFixedPoints
public import NcCubic.PaperStackRelativeProjected

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory SchemeOrbit Family
open RelativeAction RelativeScheme JacobiEquations
open ProjectiveAut (Poisson)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

open Stacks.Groupoids RelativePGL StackQuotient
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Suitable.pointTopology autGrp ptGrp
namespace Projective
variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 0 < n+1)

theorem fixed_square_with_objects :
    ∃ (i : (ProjectiveAut.presentation F hN).Hom (projectivePairAction hN).groupoid)
      (p : (ProjectiveAut.presentation F hN).Hom (gerbe F)),
      Cartesian i p (forgetProjective hN).hom (stabilizer F hN) ∧
      FullyFaithful i ∧ SourceCartesian p ∧
      HEq i.mapObjects (inclusion F hN ≫ pairMap hN) := by
  rw [fixed_groupoid]
  exact ⟨_,_,(gerbe_cartesian F hN).paste (cartesian hN),
    (fixed_full F hN).comp (pairFraming hN).fullyFaithful,gerbe_source F hN,HEq.rfl⟩

variable {C : BigFppfSite.{0}} {hN : 0 < n+1} (s : Supports C hN) (h : Sites C hN)

theorem exists_fibre_map :
    ∃ j : (h.fixed F).points → s.pair.points, Continuous j ∧ Function.Injective j ∧
      Set.range j = forgetPoints s ⁻¹' {cubicPoint s F} ∧
      ∀ x : (Poisson F).left, j ((h.fixed F).atlas x) =
        s.project (space hN ((inclusion F hN).left x)) := by
  obtain ⟨i,p,e,hi,_,ho⟩ := fixed_square_with_objects F hN
  obtain ⟨hi',hr⟩ := fixed_fibre_points s h F e hi
  let j := mapPoints (h.fixed F) s.pair i
  have hj (x : (Poisson F).left) :
      j ((h.fixed F).atlas x) = s.pair.atlas ((inclusion F hN ≫ pairMap hN).left x) := by
    exact (map_atlas (h.fixed F) s.pair i x).trans
      (congrArg (fun f : Poisson F ⟶ Pairs (n+1) => s.pair.atlas (f.left x)) (eq_of_heq ho))
  refine ⟨j,?_,hi',hr,fun x => ?_⟩
  · apply (ProjectiveAut.stackChart F (h.fixed F)).quotient.continuous_iff.mpr
    rw [show j ∘ (h.fixed F).atlas =
      s.pair.atlas ∘ (inclusion F hN ≫ pairMap hN).left from funext hj]
    exact (s.pair.atlas_chart (RelativePGL.source_smooth hN (projectivePairAction hN))).continuous.comp
      (inclusion F hN ≫ pairMap hN).left.continuous
  · rw [hj,Supports.project,Function.comp_apply,frameProjection,Function.comp_apply,
      Homeomorph.symm_apply_apply]
    rfl

end Projective
end NcCubic.Paper.RelativeFibre
