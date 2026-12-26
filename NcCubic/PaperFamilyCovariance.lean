/- The self-Schouten coefficients transform tensorially under GL. The
equations generate the same ideal, with no restriction on nilpotents. -/
module
public import NcCubic.PaperFamilyDerivative

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

theorem cyclic_leg (q r : Pair N A) (i j k : Fin N) :
    cyclic q r i j k = leg q r i j k + leg q r j k i + leg q r k i j := by
  simp only [leg,derivative_apply,cyclic,Finset.sum_add_distrib]

theorem cyclic_transform (g : GLN N A) (q r : Pair N A) (i j k : Fin N) :
    cyclic (bivectorTransform g q) (bivectorTransform g r) i j k =
      threeTransform g (cyclic q r) i j k := by
  rw [cyclic_leg,leg_transform,leg_transform,leg_transform,
    threeTransform_cycle g _ i j k,threeTransform_cycle g _ j k i,threeTransform_cycle g _ i j k]
  simp only [threeTransform,cyclic_leg,map_add,mul_add,Finset.sum_add_distrib]

theorem self_transform (g : GLN N A) (F : Form N A) (P : Exterior N A) (i j k : Fin N) :
    self (transform g F) (ordered (tensorTransform g P)) (i,j,k) =
      threeTransform g (fun a b c => self F (ordered P) (a,b,c)) i j k := by
  simp only [self,contraction_transform,cyclic_transform,threeTransform,
    map_add,mul_add,Finset.sum_add_distrib]

def Jacobi (F : Form N A) (P : Exterior N A) := ∀ t, self F (ordered P) t = 0

theorem jacobi_transform (g : GLN N A) {F : Form N A} {P : Exterior N A}
    (h : Jacobi F P) : Jacobi (transform g F) (tensorTransform g P) := by
  rintro ⟨i,j,k⟩
  rw [self_transform]
  unfold Jacobi at h
  simp [threeTransform,h]

theorem jacobi_transform_iff (g : GLN N A) (F : Form N A) (P : Exterior N A) :
    Jacobi (transform g F) (tensorTransform g P) ↔ Jacobi F P := by
  refine ⟨fun h => ?_,jacobi_transform g⟩
  have ht := jacobi_transform g⁻¹ h
  rw [← AlgHom.comp_apply,← transform_mul,← LinearMap.comp_apply,← tensorTransform_mul,
    inv_mul_cancel,transform_one,tensorTransform_one] at ht
  exact ht

theorem jacobi_base (f : A →+* B) {F : Form N A} {P : Exterior N A}
    (h : Jacobi F P) : Jacobi (map f F) (tensorBase f P) := by
  intro t
  rw [ordered_base,self_map,h,map_zero]

theorem ideal_le_iff (F : Form N A) (P : Exterior N A) (f : A →+* B) :
    equationsIdeal F (ordered P) ≤ RingHom.ker f ↔ Jacobi (map f F) (tensorBase f P) := by
  rw [le_ker_iff,Jacobi,ordered_base]

theorem equations_transform (g : GLN N A) (F : Form N A) (P : Exterior N A) :
    equationsIdeal (transform g F) (ordered (tensorTransform g P)) = equationsIdeal F (ordered P) := by
  have he (I : Ideal A) :
      equationsIdeal (transform g F) (ordered (tensorTransform g P)) ≤ I ↔
        equationsIdeal F (ordered P) ≤ I := by
    let f := Ideal.Quotient.mk I
    have hf : RingHom.ker f = I := Ideal.mk_ker
    rw [← hf,ideal_le_iff,ideal_le_iff,← transform_base,← tensorTransform_base,
      jacobi_transform_iff]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end NcCubic.Paper.Family
