/- Comparison of the coordinate action with geometric pushforward
after any scalar extension, including to nonreduced algebras. -/
module
public import NcCubic.PaperAutPush

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open Family JacobiEquations
open ProjectiveAut (group lift)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] (F : Equation (n+1) A)

theorem tensor_of_lift (g : group F) {M : Change (n+1) A}
    (hM : M ∈ ProjectiveAut.stabilizer F) (he : ProjectiveAut.project M = g.val)
    (P : Exterior (n+1) A) : Change.tensor (lift F g) P = Change.tensor M P := by
  obtain ⟨u,hu⟩ := (ProjectiveAut.project_eq F (Nat.succ_pos _) hM
    (ProjectiveAut.lift_mem F g)).mp (he.trans (ProjectiveAut.project_lift F g).symm)
  rw [← hu,Change.tensor_mul,Change.center_tensor]

variable [Algebra A R] [Algebra ℂ R]

/-- A test point of the affine Poisson scheme is acted on by actual
pushforward of its chart brackets. The acting group element is defined
over the original base. -/
theorem action_pushes_point (g : group F) (x : ChartAlgebra F.form →ₐ[A] R) :
    let G := F.base (algebraMap A R)
    Pushes G (action G (ProjectiveAut.groupMap F (algebraMap A R) g))
      (G.bivector (solutions F.form x).val)
      (G.bivector (solutions F.form (x.comp (ProjectiveAut.action F g).toAlgHom)).val) := by
  let G := F.base (algebraMap A R)
  let g' := ProjectiveAut.groupMap F (algebraMap A R) g
  have he : ProjectiveAut.project (Change.base (algebraMap A R) (lift F g)) = g'.val := by
    exact congrArg (Matrix.ProjGenLinGroup.map (algebraMap A R)) (ProjectiveAut.project_lift F g)
  have h := action_pushes G g' (solutions F.form x).val
  rw [tensor_of_lift G g' (ProjectiveAut.base_mem F _ (ProjectiveAut.lift_mem F g)) he,
    ← ProjectiveAut.action_eval] at h
  exact h

end NcCubic.Paper.SchemeAut
