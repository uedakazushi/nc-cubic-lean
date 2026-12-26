/- The automorphism functor on all affine complex test schemes, with
its group law. Only surjectivity uses linearization on complex points.
No linearization assumption is made on a nonreduced test algebra. -/
module
public import NcCubic.PaperAutFaithful
public import NcCubic.PaperAutDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family
open ProjectiveAut (group constant lift)
open Constant
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1) (hLin : LinearAction.Linear F)
  (A : Type) [CommRing A] [Algebra ℂ A]

include hN hLin in
theorem onto : Function.Surjective (action (source F A)) := by
  intro φ
  obtain ⟨k,ψ,rfl⟩ := Approximation.descent F (by omega) φ
  have : Algebra.FiniteType ℂ (Approximation.ring k) :=
    k.unop.val.fg_iff_finiteType.mp k.unop.property
  obtain ⟨x,rfl⟩ := onto_finiteType F hN hLin ψ
  exact ⟨constant F (Nat.succ_pos n) A ((Approximation.incl k).comp x),
    (extend_fromLabels F x (Approximation.incl k)).symm⟩

/-- The group of all scheme automorphisms over Spec A of the fixed
cubic after base change is its projective stabilizer over A. -/
def equivalence :
    Aut (over (F.base (algebraMap ℂ A))) ≃* group (F.base (algebraMap ℂ A)) :=
  (MulEquiv.ofBijective (action (source F A))
    ⟨faithful F A (by omega),onto F hN hLin A⟩).symm

theorem equivalence_symm (p : group (source F A)) :
    (equivalence F hN hLin A).symm p = action (source F A) p := rfl

theorem equivalence_morphism (φ : aut F A) :
    arrow (source F A) φ =
      morphism (source F A) (lift _ (equivalence F hN hLin A φ)).1
        (lift_in_group _ (equivalence F hN hLin A φ)) := by
  rw [← action_eq,← equivalence_symm F hN hLin A,MulEquiv.symm_apply_apply]

/-- This isomorphism is natural for all maps of complex algebras. -/
theorem equivalence_natural {B : Type} [CommRing B] [Algebra ℂ B] (e : A →ₐ[ℂ] B) (φ : aut F A) :
    (equivalence F hN hLin B (extend F e φ)).val =
      Matrix.ProjGenLinGroup.map e.toRingHom (equivalence F hN hLin A φ).val := by
  obtain ⟨p,rfl⟩ := onto F hN hLin A φ
  rw [extend,action_change,← equivalence_symm F hN hLin A,← equivalence_symm F hN hLin B,
    MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,groupChange_val]

/-- The finite constant scheme represents the functor of actual
automorphisms. -/
def constantEquiv : ((group F → ℂ) →ₐ[ℂ] A) ≃ Aut (over (source F A)) :=
  (constant F (Nat.succ_pos n) A).trans (equivalence F hN hLin A).symm.toEquiv

theorem constantEquiv_natural {B : Type} [CommRing B] [Algebra ℂ B] (e : A →ₐ[ℂ] B)
    (x : (group F → ℂ) →ₐ[ℂ] A) :
    extend F e (constantEquiv F hN hLin A x) = constantEquiv F hN hLin B (e.comp x) :=
  extend_fromLabels F x e

theorem constantEquiv_evaluation (g : group F) :
    constantEquiv F hN hLin A (evaluation A g) =
      change F (source F A) (algebraMap ℂ A) rfl (LinearAction.action F (by omega) g) :=
  constant_action F A g

end NcCubic.Paper.SchemeAut
