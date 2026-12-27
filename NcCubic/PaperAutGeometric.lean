/- On the actual affine test points, the action used in the fixed
quotient is precisely geometric pushforward. -/
module
public import NcCubic.PaperAutGroup
public import NcCubic.PaperAutGroupAction
public import NcCubic.PaperAutPushUnique

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open ProjectiveAut (group Poisson)
open Constant (source)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)
  (A : Type) [CommRing A] [Algebra ℂ A]

def poissonPoints : (affine A ⟶ Poisson F) ≃ {B : Bivector (source F A) // B.Poisson} :=
  (affineHom A (ChartAlgebra F.form)).trans (F.representPoisson hN)

theorem poissonPoints_apply (x : affine A ⟶ Poisson F) :
    (poissonPoints F hN A x).val = (source F A).bivector
      (tensorBase (coord A).symm.toAlgHom.toRingHom (sectionTensor F x)) := by
  apply congrArg (source F A).bivector
  exact solutions_comp F.form (coord A).symm.toAlgHom (hom _ _ x)

theorem automorphisms_push (p : Sections F (affine A)) (x : affine A ⟶ Poisson F) :
    Pushes (source F A) (automorphisms F hN A p) (poissonPoints F hN A x).val
      (poissonPoints F hN A (pushed F p x)).val := by
  rw [automorphisms_action,poissonPoints_apply,poissonPoints_apply,sectionTensor_pushed,
    tensor_change F _ _ _ (affineProjective_val F A p)]
  exact action_pushes _ _ _

/-- The acting group is the full group of geometric automorphisms,
and the action agrees with pushforward on all regular functions on
common refinements of the standard charts. -/
theorem automorphisms_push_iff (p : Sections F (affine A)) (x y : affine A ⟶ Poisson F) :
    pushed F p x = y ↔ Pushes (source F A) (automorphisms F hN A p)
      (poissonPoints F hN A x).val (poissonPoints F hN A y).val := by
  have h := automorphisms_push F hN A p x
  exact ⟨fun he => he ▸ h,fun h' => (poissonPoints F hN A).injective (Subtype.ext (h.unique h'))⟩

theorem stabilizer_iff (p : Sections F (affine A)) (x : affine A ⟶ Poisson F) :
    pushed F p x = x ↔ Pushes (source F A) (automorphisms F hN A p)
      (poissonPoints F hN A x).val (poissonPoints F hN A x).val :=
  automorphisms_push_iff F hN A p x x

end NcCubic.Paper.SchemeAut
