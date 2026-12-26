/- Polynomial action on the exterior cube using the positive third
tensor power coordinates. -/
module
public import NcCubic.PaperRelativeGroupFunctor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family JacobiEquations Geometry.KoszulCoordinates
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def tensor (x : Tuple N A) (P : Exterior N A) : Exterior N A :=
  (basis N A).equivFun.symm fun s =>
    ∑ a, ∑ b, ∑ c, third x true (Fermat.sorted s 0,a) (Fermat.sorted s 1,b)
      (Fermat.sorted s 2,c) * ordered P a b c

theorem sorted_value (s : Variables N) (P : Exterior N A) :
    (basis N A).equivFun P s =
      ordered P (Fermat.sorted s 0) (Fermat.sorted s 1) (Fermat.sorted s 2) := by
  have he (v : Fin 3 → Fin N) : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [ordered,he,Fermat.sorted_coefficient]
  rfl

theorem tensor_raw (g : Change N A) (P : Exterior N A) :
    tensor (raw g) P = Change.tensor g P := by
  apply (basis N A).equivFun.injective
  funext s
  rw [tensor,LinearEquiv.apply_symm_apply,sorted_value,Change.tensor,ordered_smul]
  simp only [ordered_transform,third_raw,Finset.mul_sum,entry,direct,weight,ite_true,mul_assoc]

theorem tensor_base (f : A →+* B) (x : Tuple N A) (P : Exterior N A) :
    tensorBase f (tensor x P) = tensor (f ∘ x) (tensorBase f P) := by
  apply (basis N B).equivFun.injective
  funext s
  rw [tensor,tensorBase,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    tensor,LinearEquiv.apply_symm_apply,ordered_base]
  simp only [specialize,third,map_sum,map_mul,Function.comp_apply]

end NcCubic.Paper.RelativeGroup
