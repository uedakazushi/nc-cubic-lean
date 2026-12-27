/- Formula for the action of the constant group scheme on the Poisson
scheme over an arbitrary test scheme. -/
module
public import NcCubic.PaperAutGroupSections
public import NcCubic.PaperAutGroupTensor
public import NcCubic.PaperFixedScheme

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Family RelativeScheme JacobiEquations
open SchemeOrbit (Base)
open ProjectiveAut (group lift Poisson)
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) {S T : Over Base}

/-- The action used in the quotient groupoid. -/
def pushed (p : Sections F T) (x : T ⟶ Poisson F) : T ⟶ Poisson F :=
  let := constantGroupSchemeModObj (Poisson F) (ProjectiveAut.act F (Nat.succ_pos n))
  p • x

theorem pushed_comp (f : S ⟶ T) (p : Sections F T) (x : T ⟶ Poisson F) :
    f ≫ pushed F p x = pushed F (f ≫ p) (f ≫ x) := by
  let := constantGroupSchemeModObj (Poisson F) (ProjectiveAut.act F (Nat.succ_pos n))
  exact ModObj.comp_smul f p x

theorem pushed_const (g : group F) (x : T ⟶ Poisson F) :
    pushed F (sectionOf T g) x = x ≫ affineMap (ProjectiveAut.action F g).toAlgHom := by
  exact constantGroupSchemePoint_smul (Poisson F) (ProjectiveAut.act F (Nat.succ_pos n)) g x

def sectionTensor (x : T ⟶ Poisson F) :=
  (solutions F.form (hom (ChartAlgebra F.form) T x)).val

theorem sectionTensor_comp (f : S ⟶ T) (x : T ⟶ Poisson F) :
    sectionTensor F (f ≫ x) = tensorBase (pull f).toRingHom (sectionTensor F x) := by
  rw [sectionTensor,sectionTensor,RelativeScheme.hom_comp,solutions_comp]

theorem sectionTensor_const (g : group F) (x : T ⟶ Poisson F) :
    sectionTensor F (pushed F (sectionOf T g) x) =
      Change.tensor (lift _ (groupEquiv F T (sectionOf T g))) (sectionTensor F x) := by
  rw [pushed_const,sectionTensor,sectionTensor,hom_post,ProjectiveAut.action_eval,
    groupEquiv_constant]
  let e := algebraMap ℂ (Global T)
  have he : ProjectiveAut.project (Change.base e (lift F g)) =
      (ProjectiveAut.groupMap F e g).val :=
    congrArg (Matrix.ProjGenLinGroup.map e) (ProjectiveAut.project_lift F g)
  exact (tensor_of_lift (F.base e) _ (ProjectiveAut.base_mem _ e
    (ProjectiveAut.lift_mem F g)) he _).symm

theorem sectionTensor_pushed (p : Sections F T) (x : T ⟶ Poisson F) :
    sectionTensor F (pushed F p x) =
      Change.tensor (lift _ (groupEquiv F T p)) (sectionTensor F x) := by
  apply tensor_eq_of_sections p
  intro V f g hg
  rw [← sectionTensor_comp,pushed_comp,
    tensor_change F (pull f) _ _ (groupEquiv_natural F f p),← sectionTensor_comp,hg,
    sectionTensor_const]

end NcCubic.Paper.SchemeAut
