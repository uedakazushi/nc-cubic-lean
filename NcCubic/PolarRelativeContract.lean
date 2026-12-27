/- A linear gauge reconstructs both inverse coordinates of a normalized
lift directly from the degree-zero invariants. This avoids any global
lifting assumption on the quotient by the central torus. -/
module
public import NcCubic.PaperRelativeGroupFunctor
public import NcCubic.PaperFixedFunctor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open Family RelativeGroup ProjectiveAut
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
variable (L : Functional N)

def contract (v : Entry N → A) : A :=
  measure L (Matrix.of fun i j => v (i,j))

theorem contract_base (f : A →ₐ[ℂ] B) (v : Entry N → A) :
    f (contract L v) = contract L (fun i => f (v i)) :=
  (measure_base L f _).symm

theorem contract_entry (g : Change N A) (h : measure L g.1.val = 1) (c : A) :
    contract L (fun i => c * entry g true i) = c := by
  change measure L (c • g.1.val) = c
  rw [map_smul,h,smul_eq_mul,mul_one]

def inverseMatrix (x : Point N A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => contract L (fun a => mixed x.val a (j,i))

def inverseWeight (x : Point N A) : A :=
  contract L fun a => contract L fun b => contract L fun c => third x.val true a b c

theorem inverseMatrix_base (f : A →ₐ[ℂ] B) (x : Point N A) :
    (inverseMatrix L x).map f.toRingHom = inverseMatrix L (Point.base f x) := by
  ext i j
  exact contract_base L f (fun a => mixed x.val a (j,i))

theorem inverseWeight_base (f : A →ₐ[ℂ] B) (x : Point N A) :
    f (inverseWeight L x) = inverseWeight L (Point.base f x) := by
  simp only [inverseWeight,contract_base]
  rfl

theorem recover_matrix (g : Change N A) (h : measure L g.1.val = 1) :
    inverseMatrix L (Point.change g) = (g.1⁻¹).val := by
  ext i j
  change contract L (fun a => entry g true a * entry g false (j,i)) = entry g false (j,i)
  simp_rw [mul_comm _ (entry g false (j,i))]
  exact contract_entry L g h _

theorem recover_weight (g : Change N A) (h : measure L g.1.val = 1) :
    inverseWeight L (Point.change g) = (g.2⁻¹).val := by
  change contract L (fun a => contract L (fun b => contract L (fun c =>
    third (raw g) true a b c))) = weight g true
  simp only [third_raw,contract_entry L g h]

end NcCubic.Paper.RelativeFibre
