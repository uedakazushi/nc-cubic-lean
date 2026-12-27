/- The fibre of the relative Jacobi scheme over a chosen smooth
equation, as a cartesian square over ℂ and in schemes. -/
module
public import NcCubic.PolarRelativePair

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProjectiveAut (Poisson)
variable {N : ℕ} [NeZero N] (F : Equation N ℂ) (hN : 0 < N) {S T : Over Base}

theorem inclusion_exists :
    ∃ y : Poisson F ⟶ Total hN, y ≫ totalInc hN = fullPair F (𝟙 (Poisson F)) := by
  apply (through_iff _ _).mpr
  have h := (through_iff (smoothOpen hN) _).mp
    ⟨toPoint (Poisson F) ≫ point F hN,point_comp F hN _⟩
  rw [← fullPair_forget F (𝟙 (Poisson F))] at h
  rintro _ ⟨t,rfl⟩
  exact h ⟨t,rfl⟩

def inclusion : Poisson F ⟶ Total hN := (inclusion_exists F hN).choose

theorem inclusion_inc : inclusion F hN ≫ totalInc hN = fullPair F (𝟙 (Poisson F)) :=
  (inclusion_exists F hN).choose_spec

theorem inclusion_comp (x : T ⟶ Poisson F) :
    (x ≫ inclusion F hN) ≫ totalInc hN = fullPair F x := by
  rw [Category.assoc,inclusion_inc,fullPair_comp,Category.comp_id]

instance : Mono (inclusion F hN) where
  right_cancellation x y e := by
    apply fullPair_injective F
    rw [← inclusion_comp F hN x, e, inclusion_comp]

theorem inclusion_projection : inclusion F hN ≫ RelativeScheme.projection hN =
    toPoint (Poisson F) ≫ point F hN := by
  rw [← cancel_mono (baseInc hN),point_comp,Category.assoc,projection_inc,
    ← Category.assoc,inclusion_inc,fullPair_forget]

theorem fibre :
    IsPullback (inclusion F hN) (toPoint (Poisson F)) (RelativeScheme.projection hN)
      (point F hN) := by
  apply IsPullback.mk' (inclusion_projection F hN)
  · exact fun _ _ _ e _ => (cancel_mono (inclusion F hN)).mp e
  intro T y z e
  have he : (y ≫ totalInc hN) ≫ forgetPair N = constantCubic F T := by
    rw [Category.assoc, ← projection_inc,← Category.assoc,e,point_comp]
  obtain ⟨x,hx⟩ := through_fullPair F _ he
  exact ⟨x,(cancel_mono (totalInc hN)).mp ((inclusion_comp F hN _).trans hx),unique _ _⟩

theorem scheme_fibre :
    IsPullback (inclusion F hN).left (Poisson F).hom (RelativeScheme.projection hN).left
      (point F hN).left :=
  (fibre F hN).map (Over.forget Base)

end NcCubic.Paper.RelativeFibre
