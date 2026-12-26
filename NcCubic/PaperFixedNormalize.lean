/- A slice for projective matrices cut out by one linear functional.
The choice of a functional meeting every stabilizer orbit will be
made after proving each slice is finite. -/
module
public import NcCubic.PaperFixedGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev Functional (N : ℕ) := Fin N → Fin N → ℂ

def measure (L : Functional N) : Matrix (Fin N) (Fin N) A →ₗ[A] A where
  toFun M := ∑ i, ∑ j, algebraMap ℂ A (L i j) * M i j
  map_add' M H := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable (L : Functional N)

theorem measure_base (f : A →ₐ[ℂ] B) (G : Matrix (Fin N) (Fin N) A) :
    measure L (G.map f) = f (measure L G) := by
  simp only [measure,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,AlgHom.commutes,Matrix.map_apply]

theorem measure_scalar (g : GLN N A) (u : Aˣ) :
    measure L (g * scalar N u).val = (u : A) * measure L g.val := by
  have he : (g * scalar N u).val = (u : A) • g.val := by
    ext i j
    simp [Units.val_mul,Matrix.mul_apply,Matrix.diagonal_apply,mul_comm]
  rw [he,map_smul,smul_eq_mul]

def coordinate (i j : Fin N) : Functional N := fun a b =>
  if i = a ∧ j = b then 1 else 0

theorem measure_coordinate (i j : Fin N) (M : Matrix (Fin N) (Fin N) A) :
    measure (coordinate i j) M = M i j := by
  simp [measure,coordinate,ite_mul,apply_ite,ite_and]

abbrev Normalized (F : Equation N A) (L : Functional N) :=
  {g : Change N A // g ∈ stabilizer F ∧ measure L g.1.val = 1}

def forget (F : Equation N A) : Normalized F L → group F :=
  fun g => ⟨project g.val,⟨g.val,g.property.1,rfl⟩⟩

theorem forget_injective (F : Equation N A) (hN : 0 < N) :
    Function.Injective (forget L F) := by
  rintro ⟨g,hg,hg'⟩ ⟨h,hh,hh'⟩ he
  obtain ⟨u,rfl⟩ := (project_eq F hN hg hh).mp (congrArg Subtype.val he)
  change measure L (g.1 * scalar N u).val = 1 at hh'
  rw [measure_scalar,hg',mul_one] at hh'
  have hu : u = 1 := Units.ext hh'
  apply Subtype.ext
  simp only [hu,Change.center,one_pow,map_one]
  exact (mul_one g).symm

end NcCubic.Paper.ProjectiveAut
