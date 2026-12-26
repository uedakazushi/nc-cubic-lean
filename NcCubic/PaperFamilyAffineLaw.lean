/- The affine-base part of the relative representation and Jacobi
theorems, including arbitrary test algebras and true tensor products. -/
module
public import NcCubic.PaperFamilyLocalAction
public import NcCubic.PaperFamilyHypersurface

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
open scoped TensorProduct

universe u v
variable {N : ℕ} (hN : 5 ≤ N)
  {A : Type u} [CommRing A] [Algebra ℂ A] (F : Equation N A)

/-- Global bivectors mean compatible relative skew biderivations on
the actual affine charts of the hypersurface. Section operations are
pointwise on all regular functions there. -/
def SectionLaw : Prop :=
  (∀ p : PrimeSpectrum A, ∃ d, coefficients F.form d ∉ p.asIdeal) ∧
  (∀ P : Exterior N A, (F.bundleEquiv hN (P ⊗ₜ[A] F.generator)).val = (F.bivector P).values) ∧
  Function.Bijective F.bivector ∧
  (∀ (P : Exterior N A) i a b, ((F.bivector P).bracket i).entry a b =
    F.chart i (eulerWedge2 (contraction F.form (ordered P)) i a b)) ∧
  (∀ (P : Exterior N A), (F.bivector P).Poisson ↔ Jacobi F.form P) ∧
  ((F.base C).schoutenIdeal (Change.genericTensor N A) = universalIdeal F.form) ∧
  (∃ s : Set (Parameters N A), s.Finite ∧ (∀ p ∈ s, p.IsHomogeneous 2) ∧
    universalIdeal F.form = Ideal.span s) ∧
  (∀ (u : Aˣ) (P : Exterior N A),
    F.onOverlap (F.scale u) (F.scale_line u)
      ((F.scale u).frame (by omega) ((↑u⁻¹ : A) • P)) = F.frame (by omega) P ∧
    ∀ (i : Fin N) (x y : F.Chart i),
      F.scaleChart u i ((F.bivector P).values i x y) =
        ((F.scale u).bivector ((↑u⁻¹ : A) • P)).values i
          (F.scaleChart u i x) (F.scaleChart u i y))

theorem section_law : SectionLaw hN F :=
  ⟨standard_cover (by omega) F,F.bundleEquiv_apply hN,F.bivector_bijective hN,
    fun P i a b => ((F.encodes_bivector P).entry i a b).symm,F.bivector_poisson_iff hN,
    F.universal_schoutenIdeal hN,universalIdeal_quadrics F.form,
    fun u P => ⟨F.frame_scale (by omega) u P,F.values_scale u P⟩⟩

variable (B : Type v) [CommRing B] [Algebra ℂ B] [Algebra A B]

/-- All three comparisons are tensor products over A. In particular
the geometric Jacobi condition is represented on every base change. -/
def BaseChangeLaw : Prop :=
  let f := algebraMap A B
  (∀ (i : Fin N) (x : F.Chart i), F.chartBase i ((1 : B) ⊗ₜ[A] x) = F.baseChart f i x) ∧
  (∀ (s : F.sections hN) (i : Fin N) (x y : F.Chart i),
    F.baseChart f i (s.val i x y) =
      (F.sectionBase hN ((1 : B) ⊗ₜ[A] s)).val i (F.baseChart f i x) (F.baseChart f i y)) ∧
  (∀ (b : B) (p : Parameters N A), baseChange F.form (b ⊗ₜ[A] quotient F.form p) =
    quotient (map f F.form) (b • map f p)) ∧
  Function.Bijective (F.representPoisson (B := B) hN) ∧
  (∀ (φ : ChartAlgebra F.form →ₐ[A] B),
    (F.representPoisson hN φ).val =
      (F.base f).bivector (parametersEquiv N A B (φ.comp (quotient F.form)))) ∧
  ∀ P : Exterior N A, equationsIdeal F.form (ordered P) ≤ RingHom.ker f ↔
    ((F.base f).bivector (tensorBase f P)).Poisson

theorem baseChange_law : BaseChangeLaw hN F B :=
  ⟨F.chartBase_apply,F.sectionBase_values hN,baseChange_apply F.form,
    (F.representPoisson hN).bijective,F.representPoisson_apply hN,
    fun P => F.le_kernel_iff_poisson hN P (algebraMap A B)⟩

end NcCubic.Paper.Family
