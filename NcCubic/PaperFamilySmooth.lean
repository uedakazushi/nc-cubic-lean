/- An ideal-theoretic condition for a family of cubics to lie in the
smooth open. It is preserved by arbitrary base change. -/
module
public import NcCubic.PaperFamilyVariables
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def gradientIdeal (F : Form N A) : Ideal (Form N A) := Ideal.span (Set.range fun i => pderiv i F)

def SmoothGradient (F : Form N A) : Prop := ∀ i, X i ∈ (gradientIdeal F).radical

theorem gradient_le_iff (F : Form N A) (J : Ideal (Form N A)) :
    gradientIdeal F ≤ J ↔ ∀ i, pderiv i F ∈ J := by
  rw [gradientIdeal,Ideal.span_le,Set.range_subset_iff]
  rfl

theorem gradient_base (f : A →+* B) (F : Form N A) :
    gradientIdeal (map f F) = Ideal.map (map f) (gradientIdeal F) := by
  rw [gradientIdeal,gradientIdeal,Ideal.map_span,← Set.range_comp]
  simp only [Function.comp_def,pderiv_map]

theorem SmoothGradient.base {F : Form N A} (h : SmoothGradient F) (f : A →+* B) :
    SmoothGradient (map f F) := by
  intro i
  rw [gradient_base,← map_X f i]
  apply Ideal.map_radical_le
  exact Ideal.mem_map_of_mem _ (h i)

theorem SmoothGradient.scale {F : Form N A} (h : SmoothGradient F) (u : Aˣ) :
    SmoothGradient (C (u : A) * F) := by
  have he : gradientIdeal F ≤ gradientIdeal (C (u : A) * F) := by
    rw [gradient_le_iff]
    intro i
    have hd := (gradient_le_iff _ _).mp (le_refl (gradientIdeal (C (u : A) * F))) i
    have hh := Ideal.mul_mem_left _ (C (↑u⁻¹ : A)) hd
    rwa [pderiv_C_mul,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] at hh
  exact fun i => Ideal.radical_mono he (h i)

theorem gradient_transform (g : GLN N A) (F : Form N A) :
    Ideal.map (transform g).toRingHom (gradientIdeal F) ≤ gradientIdeal (transform g F) := by
  rw [Ideal.map_le_iff_le_comap,gradient_le_iff]
  intro i
  change transform g (pderiv i F) ∈ gradientIdeal (transform g F)
  rw [← transform_gradient]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
    ((gradient_le_iff _ _).mp le_rfl j)

theorem SmoothGradient.transform {F : Form N A} (h : SmoothGradient F) (g : GLN N A) :
    SmoothGradient (Family.transform g F) := by
  have he (i : Fin N) : Family.transform g (X i) ∈
      (gradientIdeal (Family.transform g F)).radical :=
    Ideal.radical_mono (gradient_transform g F)
      (Ideal.map_radical_le (Family.transform g).toRingHom
        (Ideal.mem_map_of_mem (Family.transform g).toRingHom (h i)))
  intro i
  have hh : Family.transform g (Family.transform g⁻¹ (X i)) = X i := by
    rw [← AlgHom.comp_apply,← transform_mul,mul_inv_cancel,transform_one]
    rfl
  rw [← hh,transform_X g⁻¹,linearForm,map_sum]
  exact Ideal.sum_mem _ fun j _ => by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (he j)

theorem smooth_iff_isolated {K : Type*} [Field K] [IsAlgClosed K] (F : Form N K) :
    SmoothGradient F ↔ ∀ x : Fin N → K, (∀ i, eval x (pderiv i F) = 0) → x = 0 := by
  have he (x : Fin N → K) :
      x ∈ zeroLocus K (gradientIdeal F) ↔ ∀ i, eval x (pderiv i F) = 0 := by
    rw [gradientIdeal,zeroLocus_span]
    simp
  unfold SmoothGradient
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  constructor
  · intro h x hx
    funext i
    simpa using h i x ((he x).mpr hx)
  · intro h i x hx
    rw [h x ((he x).mp hx)]
    simp

end NcCubic.Paper.Family
