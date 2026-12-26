/- Combining a projective coordinate change with a rescaling of the
local equation. -/
module
public import NcCubic.PaperFamilyAlgebra

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial

abbrev Change (N : ℕ) (A : Type*) [CommRing A] := GLN N A × Aˣ
namespace Change
variable {N : ℕ} {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

def base (f : A →+* B) : Change N A →* Change N B :=
  (Matrix.GeneralLinearGroup.map f).prodMap (Units.map f.toMonoidHom)

variable (g h : Change N A)

theorem base_comp (f : A →+* B) (k : B →+* D) :
    base k (base f g) = base (k.comp f) g := rfl

def cubic (F : Form N A) : Form N A := C (g.2 : A) * transform g.1 F
def tensor (P : Exterior N A) : Exterior N A := (↑g.2⁻¹ : A) • tensorTransform g.1 P

theorem tensor_base (f : A →+* B) (P : Exterior N A) :
    tensor (base f g) (tensorBase f P) = tensorBase f (tensor g P) := by
  rw [tensor,tensor,tensorBase_smul,← tensorTransform_base]
  rfl

theorem cubic_base (f : A →+* B) (F : Form N A) :
    cubic (base f g) (map f F) = map f (cubic g F) := by
  rw [cubic,cubic,map_mul,map_C,← transform_base]
  rfl

theorem tensor_mul (P : Exterior N A) : tensor (g*h) P = tensor g (tensor h P) := by
  simp only [tensor,Prod.fst_mul,Prod.snd_mul,tensorTransform_mul,mul_inv_rev,Units.val_mul,
    LinearMap.comp_apply,map_smul,smul_smul,mul_comm]

theorem cubic_mul (F : Form N A) : cubic (g*h) F = cubic g (cubic h F) := by
  simp only [cubic,Prod.fst_mul,Prod.snd_mul,Units.val_mul,map_mul,transform_mul,transform_C,
    AlgHom.comp_apply,mul_assoc]

theorem tensor_one (P : Exterior N A) : tensor 1 P = P := by
  simp [tensor,tensorTransform_one]

theorem cubic_one (F : Form N A) : cubic 1 F = F := by
  simp [cubic,transform_one]

theorem ideal_eq (F : Form N A) (P : Exterior N A) :
    equationsIdeal (cubic g F) (ordered (tensor g P)) = equationsIdeal F (ordered P) := by
  rw [cubic,tensor,ordered_smul,equationsIdeal_rescale,equations_transform]

theorem contraction_eq (F : Form N A) (P : Exterior N A) :
    contraction (cubic g F) (ordered (tensor g P)) =
      bivectorTransform g.1 (contraction F (ordered P)) := by
  rw [cubic,tensor,ordered_smul,contraction_rescale,contraction_transform]

theorem cubic_homogeneous {F : Form N A} (hF : F.IsHomogeneous 3) :
    (cubic g F).IsHomogeneous 3 :=
  (transform_homogeneous hF _).C_mul _

theorem smooth {F : Form N A} (hF : SmoothGradient F) : SmoothGradient (cubic g F) :=
  (hF.transform g.1).scale g.2

def center (N : ℕ) (u : Aˣ) : Change N A := (scalar N u,u^3)

theorem center_cubic (u : Aˣ) {F : Form N A} (hF : F.IsHomogeneous 3) :
    cubic (center N u) F = F := by
  rw [cubic,center,transform_scalar u hF,← mul_assoc,← map_mul,
    ← Units.val_pow_eq_pow_val,inv_pow,Units.mul_inv,map_one,one_mul]

theorem center_tensor (u : Aˣ) (P : Exterior N A) : tensor (center N u) P = P := by
  rw [tensor,center,tensorTransform_scalar,smul_smul,← Units.val_pow_eq_pow_val,
    Units.inv_mul,one_smul]

end Change
end NcCubic.Paper.Family
