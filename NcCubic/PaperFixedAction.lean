/- Coordinate action on the affine Poisson scheme. A lift acts by
a genuine tensor transformation and its pullback preserves the full
Jacobi ideal. The center acts trivially. -/
module
public import NcCubic.PaperFixedFunctor

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family JacobiEquations
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] (F : Equation N A)

def lift (p : group F) : Change N A := p.property.choose

theorem lift_mem (p : group F) : lift F p ∈ stabilizer F := p.property.choose_spec.1
theorem project_lift (p : group F) : project (lift F p) = p.val := p.property.choose_spec.2

def pull (p : group F) := Change.pull (lift F p)

theorem pull_of_lift (hN : 0 < N) (p : group F) {g : Change N A}
    (hg : g ∈ stabilizer F) (hp : project g = p.val) : pull F p = Change.pull g := by
  obtain ⟨u,hu⟩ := (project_eq F hN hg (lift_mem F p)).mp (hp.trans (project_lift F p).symm)
  rw [pull,← hu,Change.pull_mul,Change.pull_center,AlgHom.id_comp]

theorem pull_one (hN : 0 < N) : pull F 1 = AlgHom.id A _ :=
  (pull_of_lift F hN 1 (stabilizer F).one_mem (map_one _)).trans Change.pull_one

theorem pull_mul (hN : 0 < N) (p q : group F) : pull F (p*q) = (pull F q).comp (pull F p) := by
  rw [pull_of_lift F hN (p*q) ((stabilizer F).mul_mem (lift_mem F p) (lift_mem F q))
    (by rw [map_mul,project_lift,project_lift]; rfl),Change.pull_mul]
  rfl

theorem pull_ideal (p : group F) :
    (universalIdeal F.form).map (pull F p).toRingHom = universalIdeal F.form := by
  have h := Change.transition_ideal (lift F p) F.form
  rw [show Change.cubic (lift F p) F.form = F.form from lift_mem F p] at h
  exact h.symm

def action (p : group F) : ChartAlgebra F.form ≃ₐ[A] ChartAlgebra F.form :=
  Ideal.quotientEquivAlg _ _ (Change.transition (lift F p)) (pull_ideal F p).symm

theorem action_mk (p : group F) (x : Parameters N A) :
    action F p (quotient F.form x) = quotient F.form (pull F p x) := rfl

theorem action_one (hN : 0 < N) (x : ChartAlgebra F.form) : action F 1 x = x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun f : Parameters N A →ₐ[A] Parameters N A => quotient F.form (f y))
    (pull_one F hN)

theorem action_mul (hN : 0 < N) (p q : group F) (x : ChartAlgebra F.form) :
    action F (p*q) x = action F q (action F p x) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun f : Parameters N A →ₐ[A] Parameters N A => quotient F.form (f y))
    (pull_mul F hN p q)

theorem action_eval [Algebra A B] (p : group F) (x : ChartAlgebra F.form →ₐ[A] B) :
    (solutions F.form (x.comp (action F p).toAlgHom)).val =
      Change.tensor (Change.base (algebraMap A B) (lift F p)) (solutions F.form x).val :=
  Change.pull_eval (lift F p) (x.comp (quotient F.form))

theorem action_contraction [Algebra A B] (p : group F) (x : ChartAlgebra F.form →ₐ[A] B) :
    contraction (F.base (algebraMap A B)).form
      (ordered (solutions F.form (x.comp (action F p).toAlgHom)).val) =
    bivectorTransform (Change.base (algebraMap A B) (lift F p)).1
      (contraction (F.base (algebraMap A B)).form (ordered (solutions F.form x).val)) := by
  rw [action_eval]
  have h := Change.contraction_eq (Change.base (algebraMap A B) (lift F p))
    (F.base (algebraMap A B)).form (solutions F.form x).val
  rw [show Change.cubic (Change.base (algebraMap A B) (lift F p))
      (F.base (algebraMap A B)).form = (F.base (algebraMap A B)).form from
    base_mem F _ (lift_mem F p)] at h
  exact h

end NcCubic.Paper.ProjectiveAut
