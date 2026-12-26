/- Change of scalars for the exterior-cube tensor. -/
module
public import NcCubic.PaperFamilyExterior
public import NcCubic.PaperFermatParameters
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations Geometry.KoszulCoordinates
variable {N : ℕ} {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

theorem ordered_injective : Function.Injective (ordered (N := N) (A := A)) := by
  intro P Q h
  apply (basis N A).repr.injective
  ext s
  rw [← Fermat.sorted_coefficient,← Fermat.sorted_coefficient]
  have hv (v : Fin 3 → Fin N) : ![v 0,v 1,v 2] = v := by
    funext j
    fin_cases j <;> rfl
  conv_lhs => rw [← hv (Fermat.sorted s)]
  conv_rhs => rw [← hv (Fermat.sorted s)]
  exact congrFun (congrFun (congrFun h _) _) _

def tensorBase (f : A →+* B) (P : Exterior N A) : Exterior N B :=
  (basis N B).equivFun.symm fun s => f ((basis N A).equivFun P s)

theorem ordered_base (f : A →+* B) (P : Exterior N A) :
    ordered (tensorBase f P) = specialize f (ordered P) := by
  have hr := (basis N A).sum_repr P
  funext i j k
  simp only [specialize,tensorBase,Module.Basis.equivFun_symm_apply,ordered,
    map_sum,map_smul,smul_eq_mul]
  conv_rhs => rw [← hr]
  simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  exact Finset.sum_congr rfl (fun s _ => congrArg (f ((basis N A).repr P s) * ·)
    (ordered_basis_map f s i j k).symm)

theorem tensorBase_id (P : Exterior N A) : tensorBase (RingHom.id A) P = P :=
  ordered_injective (ordered_base _ _)

theorem tensorBase_comp (f : A →+* B) (g : B →+* D) (P : Exterior N A) :
    tensorBase (g.comp f) P = tensorBase g (tensorBase f P) := by
  apply ordered_injective
  rw [ordered_base,ordered_base,ordered_base]
  rfl

theorem tensorBase_smul (f : A →+* B) (r : A) (P : Exterior N A) :
    tensorBase f (r • P) = f r • tensorBase f P := by
  apply ordered_injective
  rw [ordered_base]
  funext i j k
  change f (coefficient ![i,j,k] (r • P)) = coefficient ![i,j,k] (f r • tensorBase f P)
  rw [(coefficient ![i,j,k]).map_smul r P, (coefficient ![i,j,k]).map_smul (f r) _,
    smul_eq_mul,smul_eq_mul,map_mul]
  exact congrArg (f r * ·) (congrFun (congrFun (congrFun (ordered_base f P) i) j) k).symm

theorem tensorTransform_base (f : A →+* B) (g : GLN N A) (P : Exterior N A) :
    tensorTransform (Matrix.GeneralLinearGroup.map f g) (tensorBase f P) =
      tensorBase f (tensorTransform g P) := by
  apply ordered_injective
  rw [ordered_base]
  funext i j k
  simp only [ordered_transform,ordered_base,specialize,map_sum,map_mul]
  rfl

theorem ordered_smul (r : A) (P : Exterior N A) :
    ordered (r • P) = fun i j k => r * ordered P i j k := by
  funext i j k
  exact (coefficient ![i,j,k]).map_smul r P

end NcCubic.Paper.Family
