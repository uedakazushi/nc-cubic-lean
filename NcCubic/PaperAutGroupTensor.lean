/- Restriction of pushed tensors to the clopen pieces of the source
of a section of a constant group scheme. -/
module
public import NcCubic.PaperAutGroupPieces
public import NcCubic.PaperAutPushPoint

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family RelativeScheme JacobiEquations
open SchemeOrbit (Base)
open ProjectiveAut (group lift)
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {N n : ℕ} {S T : Over Base}

def tensors (N : ℕ) (T : Over Base) :
    (T ⟶ affine (Parameters N ℂ)) ≃ Exterior N (Global T) :=
  (hom _ _).trans (parametersEquiv N ℂ (Global T))

theorem tensors_comp (f : S ⟶ T) (x : T ⟶ affine (Parameters N ℂ)) :
    tensors N S (f ≫ x) = tensorBase (pull f).toRingHom (tensors N T x) := by
  rw [tensors,tensors,Equiv.trans_apply,Equiv.trans_apply,RelativeScheme.hom_comp,parameters_comp]

theorem tensor_eq_of_sections {G : Type} (m : T ⟶ SchemeOrbit.Constant G)
    (P Q : Exterior N (Global T))
    (h : ∀ {V : Over Base} (f : V ⟶ T) (g : G), f ≫ m = sectionOf V g →
      tensorBase (pull f).toRingHom P = tensorBase (pull f).toRingHom Q) : P = Q := by
  apply (tensors N T).symm.injective
  apply on_sections m
  intro V f g hg
  apply (tensors N V).injective
  rw [tensors_comp,tensors_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact h f g hg

variable {A B : Type} [CommRing A] [CommRing B] (F : Equation (n+1) ℂ)

theorem tensor_change [Algebra ℂ A] [Algebra ℂ B] (e : A →ₐ[ℂ] B)
    (g : group (Constant.source F A)) (k : group (Constant.source F B))
    (he : k.val = Matrix.ProjGenLinGroup.map e.toRingHom g.val)
    (P : Exterior (n+1) A) :
    tensorBase e.toRingHom (Change.tensor (lift (Constant.source F A) g) P) =
      Change.tensor (lift (Constant.source F B) k) (tensorBase e.toRingHom P) := by
  let M := lift (Constant.source F A) g
  have hm := ProjectiveAut.base_mem _ e.toRingHom
    (ProjectiveAut.lift_mem (Constant.source F A) g)
  have h : Constant.source F B = (Constant.source F A).base e.toRingHom :=
    Equation.ext (Constant.form_map F e)
  rw [← h] at hm
  have hp : ProjectiveAut.project (Change.base e.toRingHom M) = k.val := by
    rw [he,← ProjectiveAut.project_lift _ g]
    rfl
  rw [tensor_of_lift _ k hm hp,Change.tensor_base]

end NcCubic.Paper.SchemeAut
