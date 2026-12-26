/- Trivializations of the tautological cubic line on the smooth
locus. A smooth equation over any nonempty set of variables is
automatically unimodular in the coefficient module. -/
module
public import NcCubic.PaperFamilyCoefficients

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
attribute [local instance] coeffFintype
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

@[ext] structure Equation (N : ℕ) (A : Type*) [CommRing A] where
  form : Form N A
  homogeneous : form.IsHomogeneous 3
  smooth : SmoothGradient form

namespace Equation
variable (F : Equation N A)

def scale (u : Aˣ) : Equation N A :=
  ⟨C (u : A) * F.form,F.homogeneous.C_mul _,F.smooth.scale u⟩

def change (g : GLN N A) : Equation N A :=
  ⟨transform g F.form,transform_homogeneous F.homogeneous g,F.smooth.transform g⟩

def base (f : A →+* B) : Equation N B :=
  ⟨map f F.form,F.homogeneous.map f,F.smooth.base f⟩

theorem scale_one : F.scale 1 = F := by
  ext1
  simp [scale]

theorem scale_scale (u v : Aˣ) : (F.scale u).scale v = F.scale (v*u) := by
  ext1
  simp [scale,mul_assoc]

theorem scale_change (u : Aˣ) (g : GLN N A) : (F.scale u).change g = (F.change g).scale u := by
  ext1
  simp only [scale,change,map_mul,transform_C]

theorem scale_base (u : Aˣ) (f : A →+* B) :
    (F.scale u).base f = (F.base f).scale (Units.map f.toMonoidHom u) := by
  ext1
  simp only [scale,base,map_mul,map_C]
  rfl

theorem change_base (g : GLN N A) (f : A →+* B) :
    (F.change g).base f = (F.base f).change (Matrix.GeneralLinearGroup.map f g) :=
  Equation.ext (transform_base _ _ _).symm

theorem coefficients_span (hN : 0 < N) :
    Ideal.span (Set.range (coefficients F.form)) = ⊤ := by
  let I := Ideal.span (Set.range (coefficients F.form))
  let f := Ideal.Quotient.mk I
  have he : map f F.form = 0 := by
    rw [← ofCoeffs_coefficients F.homogeneous,map_ofCoeffs]
    have hc : f ∘ coefficients F.form = 0 := funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    rw [hc]
    simp [ofCoeffs]
  have hs := F.smooth.base f
  rw [he] at hs
  obtain ⟨m,hm⟩ := hs ⟨0,hN⟩
  have ht : gradientIdeal (0 : Form N (A ⧸ I)) = ⊥ := by
    rw [eq_bot_iff,gradient_le_iff]
    simp
  rw [ht,Ideal.mem_bot] at hm
  have hz := congrArg (eval (fun _ => (1 : A ⧸ I))) hm
  simp only [map_pow,eval_X,one_pow,map_zero] at hz
  exact (I.eq_top_iff_one).mpr (Ideal.Quotient.eq_zero_iff_mem.mp ((map_one f).trans hz))

theorem split_coefficients (hN : 0 < N) :
    ∃ c : Coeff N → A, ∑ d, c d * coefficients F.form d = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun,F.coefficients_span hN]
  exact Submodule.mem_top

theorem form_injective (hN : 0 < N) : Function.Injective (fun a : A => a • F.form) := by
  obtain ⟨c,hc⟩ := F.split_coefficients hN
  intro a b he
  have h (d : Coeff N) : a * coefficients F.form d = b * coefficients F.form d := by
    simpa only [coefficients,coeff_smul,smul_eq_mul] using congrArg (coefficients · d) he
  calc
    a = a * ∑ d, c d * coefficients F.form d := by rw [hc,mul_one]
    _ = b * ∑ d, c d * coefficients F.form d := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by rw [mul_left_comm,h,mul_left_comm])
    _ = b := by rw [hc,mul_one]

theorem form_ne [Nontrivial A] (hN : 0 < N) : F.form ≠ 0 := by
  intro h
  exact one_ne_zero (F.form_injective hN (a₁ := 1) (a₂ := 0) (by simp [h]))

end Equation
end NcCubic.Paper.Family
