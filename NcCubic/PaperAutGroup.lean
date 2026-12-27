/- The group scheme of all automorphisms of a fixed smooth complex
cubic in at least five variables, represented on affine test schemes. -/
module
public import NcCubic.PaperAutGroupSections
public import NcCubic.PaperAutGroupAffine
public import NcCubic.PaperAut
public import NcCubic.Polar

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme
open ProjectiveAut (group groupMap constant)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)
variable (A : Type) [CommRing A] [Algebra ℂ A]

local instance : Finite (group F) := ProjectiveAut.finite_group F (Nat.succ_pos n)

/-- Coordinates of a section over an affine scheme. -/
def affineProjective : Sections F (affine A) ≃ group (Constant.source F A) :=
  (affineLabels A).trans (constant F (Nat.succ_pos n) A)

theorem affineProjective_val (p : Sections F (affine A)) :
    (affineProjective F A p).val = Matrix.ProjGenLinGroup.map
      (coord A).symm.toAlgHom.toRingHom (groupEquiv F (affine A) p).val :=
  ProjectiveAut.constant_comp F (Nat.succ_pos n) (labels _ p) (coord A).symm.toAlgHom

theorem affineProjective_mul (p q : Sections F (affine A)) :
    affineProjective F A (p*q) = affineProjective F A p * affineProjective F A q := by
  apply Subtype.ext
  rw [affineProjective_val,map_mul,Subgroup.coe_mul,map_mul,Subgroup.coe_mul,
    affineProjective_val,affineProjective_val]

def affineGroup : Sections F (affine A) ≃* group (Constant.source F A) where
  toEquiv := affineProjective F A
  map_mul' := affineProjective_mul F A

/-- A natural group isomorphism on *all* affine complex test schemes,
including those with nilpotents. -/
def automorphisms : Sections F (affine A) ≃* Aut (over (Constant.source F A)) :=
  (affineGroup F A).trans (equivalence F hN (Polar.linear F hN) A).symm

theorem automorphisms_eq (p : Sections F (affine A)) :
    automorphisms F hN A p =
      constantEquiv F hN (Polar.linear F hN) A (affineLabels A p) := rfl

theorem automorphisms_action (p : Sections F (affine A)) :
    automorphisms F hN A p = action (Constant.source F A) (affineProjective F A p) := rfl

theorem automorphisms_natural {B : Type} [CommRing B] [Algebra ℂ B]
    (e : A →ₐ[ℂ] B) (p : Sections F (affine A)) :
    Constant.extend F e (automorphisms F hN A p) =
      automorphisms F hN B (affineMap e ≫ p) := by
  rw [automorphisms_eq,automorphisms_eq,constantEquiv_natural,affineLabels_comp]

theorem automorphisms_constant (g : group F) :
    automorphisms F hN A (sectionOf (affine A) g) =
      action (Constant.source F A) (groupMap F (algebraMap ℂ A) g) := by
  rw [automorphisms_action]
  apply congrArg (action _)
  apply Subtype.ext
  rw [affineProjective,Equiv.trans_apply,affineLabels_const]
  exact Constant.constant_value F A g

end NcCubic.Paper.SchemeAut
