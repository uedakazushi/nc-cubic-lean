/- The fixed quotient on the big fppf site, with its geometric action
and its component correspondence. The bijection is specified on images,
including components with nontrivial stabilizer. -/
module
public import NcCubic.StackQuotientHomeo
public import NcCubic.StackQuotientFixed
public import NcCubic.PaperAutRepresented

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open AlgebraicGeometry CategoryTheory Family StackQuotient SchemeAut
open SchemeOrbit (Base)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)

/-- The finite constant group acts by geometric pushforward on every
test scheme. It represents the full automorphism group functor. -/
def GeometricAction (hN : 5 ≤ n+1) : Prop :=
  IsFinite (SchemeOrbit.Constant (group F)).hom ∧
  Etale (SchemeOrbit.Constant (group F)).hom ∧
  ∃ e : yonedaGrp.obj (constantGroupScheme (group F) Base) ≅ relativeAutFunctor F,
    ∀ (T : Over Base) (p : Sections F T) (x y : T ⟶ Poisson F),
      pushed F p x = y ↔ PushesOver F hN (e.hom.app (Opposite.op T) p) x y

theorem geometricAction (hN : 5 ≤ n+1) : GeometricAction F hN :=
  ⟨(finite_etale F hN).1,(finite_etale F hN).2.1,groupRepresentation F hN,
    fun _ _ _ _ => allAutomorphisms_push_iff F hN _ _ _⟩

variable {C : BigFppfSite.{0}} (H : Suitable C (presentation F (Nat.succ_pos n)))
attribute [local instance] Suitable.pointTopology

theorem stackChart : Chart (presentation F (Nat.succ_pos n)) H.atlas :=
  H.atlas_chart (by have := etale_source F (Nat.succ_pos n); infer_instance)

def stackComponents :
    Quotient (ComponentOrbit.orbit (underlying F (Nat.succ_pos n))) ≃
      irreducibleComponents H.points :=
  chartComponents F (Nat.succ_pos n) H.atlas (stackChart F H)

theorem stackComponents_image (Z : irreducibleComponents (Poisson F).left) :
    (stackComponents F H ⟦Z⟧).val = H.atlas '' Z.val := rfl

end NcCubic.Paper.ProjectiveAut
