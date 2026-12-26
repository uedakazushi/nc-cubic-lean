/- Global scheme presentation and compatibility with the moduli problem
on all standard affine charts of projective coefficient space. -/
module
public import NcCubic.PaperFamilyGlobal
public import NcCubic.PaperFamilyLocalAction
public import NcCubic.PaperFamilyHypersurface

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open Incidence AlgebraicGeometry CategoryTheory JacobiEquations MvPolynomial
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

def SchemeLaw (N : ℕ) : Prop :=
  (⨆ d : Coeff N, coeffOpen d) = ⊤ ∧
  IsClosedImmersion (closedEmbedding N) ∧
  closedEmbedding N ≫ totalProjection N = poissonProjection N ∧
  IsAffineHom (totalProjection N) ∧ IsAffineHom (poissonProjection N) ∧
  LocallyOfFinitePresentation (totalProjection N) ∧
  LocallyOfFinitePresentation (poissonProjection N) ∧
  ∀ d : Coeff N, coeffIncl d ⁻¹ᵁ smoothProjective N = smoothChart d ∧
    (Incidence.project (N := N) ⊥ ∣_ coeffOpen d) ≫ (coeffIso d).hom =
      (totalIso d).hom ≫ bundleProjection N (BaseRing d) ∧
    (Incidence.project (jacobiIdeal N) ∣_ coeffOpen d) ≫ (coeffIso d).hom =
      (poissonIso d).hom ≫ projection (chartForm d) ∧
    (jacobiIdeal N).map (matrixEval d) = universalIdeal (chartForm d)

theorem scheme_law (N : ℕ) : SchemeLaw N :=
  ⟨coeff_cover N,inferInstance,closedEmbedding_project N,
    smoothProjection_affine _,smoothProjection_affine _,smoothProjection_finite _,
    smoothProjection_finite _,fun d =>
      ⟨coeffIncl_smooth d,total_project d,poisson_project d,matrixEval_ideal d⟩⟩

variable {N : ℕ} (A : Type) [CommRing A] [Algebra ℂ A]

def ChartLaw : Prop :=
  (∀ F : Equation N A,
    (∀ x : F.hypersurface, ∃ i, x ∈ F.standardOpen i) ∧
    ∀ i, Nonempty ((F.standardOpen i).toScheme ≅ Spec (CommRingCat.of (F.Chart i))) ∧
    ∀ p : Form N A,
      F.chart_equiv i (DegreeOneChart.dehom _ (F.coordinate_degree i)
        (Ideal.Quotient.mk _ p)) = F.chart i p) ∧
  ∀ d : Coeff N,
  Function.Bijective (openEquiv d A) ∧
  Function.Bijective (chartPoints d A) ∧
  (∀ x : OpenPoint d A,
    letI := x.val.toRingHom.toAlgebra
    ∃ e : A ⊗[BaseRing d] ChartAlgebra (chartForm d) ≃ₐ[A]
        ChartAlgebra (openEquiv d A x).val.form,
      ∀ (a : A) p, e (a ⊗ₜ[BaseRing d] quotient (chartForm d) p) =
        quotient (openEquiv d A x).val.form (a • map x.val.toRingHom p)) ∧
  ∀ x : ChartPoint d A,
    (x.rep.equation.bivector x.rep.tensor).Poisson ∧
    (∀ (e : Coeff N) (g : PGLN N A), standard e (g • x.point).val →
      ∃! y : ChartPoint e A, g • x.point = y.point) ∧
    (∀ (e : Coeff N) (y : ChartPoint e A) (g : GLN N A),
      Matrix.ProjGenLinGroup.mk g • x.point = y.point ↔
        ∃ u : Aˣ, (x.rep.change g).scale u = y.rep)

theorem chart_law (h : 5 ≤ N) : ChartLaw (N := N) A :=
  ⟨fun F => ⟨F.standardOpen_cover,fun i => ⟨⟨F.standardOpen_iso i⟩,F.chart_equiv_dehom i⟩⟩,
    fun d => ⟨(openEquiv d A).bijective,(chartPoints d A).bijective,chart_specialization d A,
      fun x => ⟨x.poisson h,x.reframe,fun _ => x.action_iff⟩⟩⟩

end NcCubic.Paper.Family
