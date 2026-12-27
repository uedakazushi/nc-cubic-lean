/- The auxiliary polynomials in an equality modulo the cubic are
unrestricted. Only the degree d+1 coefficients are tested; projecting
an auxiliary polynomial to degree d-2 recovers an exact solution. -/
module
public import NcCubic.PaperFamilyEquation
public import NcCubic.Geometry.HomogeneousDivision

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving.FiniteSystem
open Family MvPolynomial

abbrev Mat (N : ℕ) (A : Type) := Matrix (Fin N) (Fin N) A
abbrev Input (N : ℕ) (A : Type) [CommRing A] :=
  Mat N A × (Fin N → Fin N → Form N A)
abbrev Row (N d : ℕ) :=
  Fin N × Fin N × {m : Fin N →₀ ℕ // m.degree = d+1}

abbrev rows (N d : ℕ) : Fintype (Row N d) := by
  letI : Fintype {m : Fin N →₀ ℕ // m.degree = d+1} :=
    (Finsupp.finite_of_degree_eq (σ := Fin N) (d+1)).fintype
  unfold Row
  infer_instance

variable {N d : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem linear_add (M P : Mat N A) (i : Fin N) :
    linearForm (M + P) i = linearForm M i + linearForm P i := by
  simp only [linearForm,Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem linear_smul (t : A) (M : Mat N A) (i : Fin N) :
    linearForm (t • M) i = t • linearForm M i := by
  simp only [linearForm,Matrix.smul_apply,smul_eq_mul,map_mul,smul_eq_C_mul,
    Finset.mul_sum,mul_assoc]

theorem linear_map (r : A →+* B) (M : Mat N A) (i : Fin N) :
    map r (linearForm M i) = linearForm (M.map r) i := by
  simp only [linearForm,map_sum,map_mul,map_C,map_X,Matrix.map_apply]

variable (F : Equation N A) (W : Fin N → Fin N → Form N A) (H : Fin N → Form N A)

def difference (M : Mat N A) (i j : Fin N) :=
  W i j * linearForm M i - H i * linearForm M j

def errorForm (x : Input N A) (i j : Fin N) :=
  difference W H x.1 i j - F.form * x.2 i j

def system (d : ℕ) : Input N A →ₗ[A] (Row N d → A) where
  toFun x a := (errorForm F W H x a.1 a.2.1).coeff a.2.2
  map_add' x y := by
    funext a
    have he : errorForm F W H (x+y) a.1 a.2.1 = errorForm F W H x a.1 a.2.1 +
        errorForm F W H y a.1 a.2.1 := by
      simp only [errorForm,difference,Prod.fst_add,Prod.snd_add,Pi.add_apply,linear_add,
        mul_add,add_sub_add_comm]
    rw [he]
    rfl
  map_smul' t x := by
    funext a
    have he : errorForm F W H (t • x) a.1 a.2.1 = t • errorForm F W H x a.1 a.2.1 := by
      simp only [errorForm,difference,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,linear_smul,
        smul_sub,mul_smul_comm]
    rw [he,coeff_smul]
    rfl

variable (hd : 2 ≤ d) (hW : ∀ i j, (W i j).IsHomogeneous d) (hH : ∀ i, (H i).IsHomogeneous d)

include hW hH in
theorem degree (M : Mat N A) (i j : Fin N) : (difference W H M i j).IsHomogeneous (d+1) :=
  ((hW i j).mul (linearForm_degree M i)).sub ((hH i).mul (linearForm_degree M j))

include hW hH hd in
theorem exact_solution (x : Input N A) (hx : system F W H d x = 0) (i j : Fin N) :
    F.form ∣ difference W H x.1 i j := by
  have hp : homogeneousComponent (d+1) (errorForm F W H x i j) = 0 := by
    ext m
    rw [coeff_homogeneousComponent]
    split
    · rename_i hm
      exact congrFun hx (i,j,⟨m,hm⟩)
    · rfl
  rw [errorForm,map_sub,homogeneousComponent_eq_self (degree W H hW hH _ _ _),
    show d+1 = 3 + (d-2) by omega,
    Geometry.homogeneousComponent_mul_homogeneous_left _ F.homogeneous,sub_eq_zero] at hp
  exact ⟨_,hp⟩

end NcCubic.Paper.Moving.FiniteSystem
