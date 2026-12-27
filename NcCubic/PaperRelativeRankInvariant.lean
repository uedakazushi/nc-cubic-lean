/- Invariance of support-rank bounds under weighted tensor change.
The closed-point calculation is by duality of the exterior action. -/
module
public import NcCubic.PaperRelativeClosedPoints
public import NcCubic.PaperRelativeActionLaw
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open Family JacobiEquations HessianCompatibility SupportConstruction
variable {N d : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def Bound (P : Exterior N A) (d : ℕ) : Prop :=
  ∀ a b c : Fin (d+1) → Covector N, evaluate 0 P (minors a b c) = 0

theorem bound_iff (F : Form N A) (P : Exterior N A) :
    Bound P d ↔ ∀ a b c : Fin (d+1) → Covector N, evaluate F P (minors a b c) = 0 := by
  have he (G : Form N A) (a b c : Fin (d+1) → Covector N) :
      evaluate G P (minors a b c) = evaluate 0 P (minors a b c) := by
    simp only [minors,← AlgHom.coe_toRingHom,RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change evaluate G P (test (a j) (b j) (c i)) = evaluate 0 P (test (a j) (b j) (c i))
    simp only [test,map_sum,map_mul,AlgHom.commutes,evaluate_X]
  simp only [Bound,he F]

theorem bound_point (F : Form N ℂ) (P : Exterior N ℂ) :
    Bound P d ↔ point F P ∈ rankLE N d := by
  rw [bound_iff F]
  exact ⟨fun h _ ⟨a,b,c,he⟩ => he ▸ h a b c,fun h a b c => h ⟨a,b,c,rfl⟩⟩

theorem change_test (g : Change N ℂ) (P : Exterior N ℂ) (a b c : Covector N) :
    c (contraction (exteriorTrivectorEquiv N (Change.tensor g P)) a b) =
      (↑g.2⁻¹ : ℂ) * (g.1.val.mulVecLin.dualMap c)
        (contraction (exteriorTrivectorEquiv N P) (g.1.val.mulVecLin.dualMap a)
          (g.1.val.mulVecLin.dualMap b)) := by
  rw [contraction_eval,contraction_eval,Change.tensor,tensorTransform,map_smul,
    exteriorTrivectorEquiv_natural]
  simp only [smul_apply,AlternatingMap.compLinearMap_apply,smul_eq_mul]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem Bound.change {P : Exterior N ℂ} (h : Bound P d) (g : Change N ℂ) :
    Bound (Change.tensor g P) d := by
  rw [bound_point 0,point_rankLE] at h ⊢
  intro a b c
  let f := g.1.val.mulVecLin.dualMap
  have he : (Matrix.of fun i j => c i (contraction
        (exteriorTrivectorEquiv N (Change.tensor g P)) (a j) (b j))) =
      (↑g.2⁻¹ : ℂ) • (Matrix.of fun i j => f (c i) (contraction
        (exteriorTrivectorEquiv N P) (f (a j)) (f (b j)))) := by
    ext i j
    exact change_test g P (a j) (b j) (c i)
  rw [he,Matrix.det_smul,h (fun j => f (a j)) (fun j => f (b j)) (fun j => f (c j)),mul_zero]

theorem Bound.complex [NeZero N] {P : Exterior N ℂ} (h : Bound P d) (x : RelativeGroup.Point N ℂ) :
    Bound (RelativeGroup.tensor x.val P) d := by
  obtain ⟨g,rfl⟩ := RelativeGroup.Point.lift x
  exact (RelativeGroup.tensor_raw g P).symm ▸ h.change g

end NcCubic.Paper.Relative
