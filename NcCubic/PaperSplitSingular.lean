/- A-v66, Remark pg-split-singular-schemes. On each standard open
meeting a chosen axis the singular scheme is a product of the affine
chart of that plane cubic and the local algebra of the other gradient. -/
module
public import NcCubic.PaperSplitSingularJacobian
public import NcCubic.PaperSplitSingularProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open AlgebraicGeometry CategoryTheory MvPolynomial
open Degeneracy hiding equation partials
open Join (slot)
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 750000

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

namespace Singular

variable {s t : Fin 2} (hst : s ≠ t) (i : Fin 3)

def planeSlice (f : T) (i : Fin 3) : Ideal T := Ideal.span {f, X i - 1}

abbrev chartRing (s : Fin 2) (i : Fin 3) :=
  sections (slot s i) ⧸ (singular hg).ideal (chart (slot s i))

abbrev chartMap (s : Fin 2) (i : Fin 3) : S →+* chartRing hg s i :=
  test (slot s i) ((singular hg).ideal (chart (slot s i)))

theorem normalization (a : Coord) : Function.Surjective (normalize a) ∧
    RingHom.ker (normalize a) = Ideal.span {X a - 1} := by
  have : IsIso (Proj.awayToSection (grading 2 0) (X a)) := by
    rw [← Proj.basicOpenIsoAway_hom _ _ (isHomogeneous_X ℂ a) Nat.one_pos]
    infer_instance
  have h := ConcreteCategory.bijective_of_isIso (Proj.awayToSection (grading 2 0) (X a))
  refine ⟨h.2.comp (DegreeOneChart.dehom_surjective (grading 2 0) (isHomogeneous_X ℂ a)), ?_⟩
  rw [Degeneracy.normalize, RingHom.ker_comp_of_injective _ h.1]
  exact DegreeOneChart.ker_dehom (grading 2 0) (s := X a) (isHomogeneous_X ℂ a)

theorem chartMap_surjective (s : Fin 2) (i : Fin 3) : Function.Surjective (chartMap hg s i) :=
  Ideal.Quotient.mk_surjective.comp (normalization _).1

include hst in
theorem chartMap_ker : RingHom.ker (chartMap hg s i) =
    productIdeal s t (planeSlice (g s) i) (gradientIdeal (g t)) := by
  let a : Coord := slot s i
  let I : Ideal S := Ideal.span {term g s} ⊔ (gradientIdeal (g t)).map (rename (slot t))
  have he : (singular hg).ideal (chart a) = I.map (normalize a) := by
    rw [chart_generators hg hst, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      gradientIdeal, Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    rfl
  change RingHom.ker (test a ((singular hg).ideal (chart a))) = _
  rw [test, ← RingHom.comap_ker, Ideal.mk_ker, he, Ideal.comap_map_of_surjective _
    (normalization a).1, ← RingHom.ker_eq_comap_bot, (normalization a).2]
  rw [productIdeal, planeSlice, Ideal.span_insert, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton, map_sub, map_one, rename_X]
  exact sup_right_comm _ _ _

/-- The actual coordinate ring of the singular scheme on the chosen
standard chart. Both factors retain their full scheme structure. -/
def chartProduct (hst : s ≠ t) :
    chartRing hg s i ≃+* (T ⧸ planeSlice (g s) i) ⊗[ℂ] JacobianAlgebra (g t) :=
  (RingHom.quotientKerEquivOfSurjective (chartMap_surjective hg s i)).symm.trans
    ((Ideal.quotEquivOfEq (chartMap_ker hg hst i)).trans (productEquiv _ _ hst).toRingEquiv)

include hst

theorem chartProduct_apply (p : S) :
    chartProduct hg i hst (chartMap hg s i p) =
      Product.splitMap s (planeSlice (g s) i) (gradientIdeal (g t)) p := by
  rw [chartProduct, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

theorem chartProduct_left (p : T) :
    chartProduct hg i hst (chartMap hg s i (rename (slot s) p)) =
      (Ideal.Quotient.mk (planeSlice (g s) i) p) ⊗ₜ[ℂ] (1 : JacobianAlgebra (g t)) := by
  rw [chartProduct_apply]
  exact DFunLike.congr_fun (Product.splitMap_left _ _ _) p

theorem chartProduct_right (p : T) :
    chartProduct hg i hst (chartMap hg s i (rename (slot t) p)) =
      (1 : T ⧸ planeSlice (g s) i) ⊗ₜ[ℂ] (Ideal.Quotient.mk (gradientIdeal (g t)) p) := by
  rw [chartProduct_apply]
  exact DFunLike.congr_fun (Product.splitMap_right _ _ hst) p

end Singular

open Singular

/-- Chart equations, product decomposition with its two structural
maps, regularity of the transverse quadrics and transverse length.
Quantification over both orders treats the two plane cubics symmetrically. -/
theorem singular_scheme (s t : Fin 2) (hst : s ≠ t) :
    RingTheory.Sequence.IsRegular T
      ((CriticalCover.enumerate (Fin 3)).map (fun j => pderiv j (g t))) ∧
    IsLocalRing (JacobianAlgebra (g t)) ∧
    Module.finrank ℂ (JacobianAlgebra (g t)) = 8 ∧
    Module.length (JacobianAlgebra (g t)) (JacobianAlgebra (g t)) = 8 ∧
    ∀ i : Fin 3,
      (singular hg).ideal (chart (slot s i)) =
        (D hg).ideal (chart (slot s i)) ⊔
          Ideal.span (Set.range fun v => normalize (slot s i) (sliceMinor g s t i v)) ∧
      (singular hg).ideal (chart (slot s i)) =
        (D hg).ideal (chart (slot s i)) ⊔
          Ideal.span (Set.range fun b =>
            normalize (slot s i) (rename (slot t) (pderiv b (g t)))) ∧
      ∃ e : chartRing hg s i ≃+* (T ⧸ planeSlice (g s) i) ⊗[ℂ] JacobianAlgebra (g t),
        (∀ p : T, e (chartMap hg s i (rename (slot s) p)) =
          (Ideal.Quotient.mk (planeSlice (g s) i) p) ⊗ₜ[ℂ] (1 : JacobianAlgebra (g t))) ∧
        (∀ p : T, e (chartMap hg s i (rename (slot t) p)) =
          (1 : T ⧸ planeSlice (g s) i) ⊗ₜ[ℂ] (Ideal.Quotient.mk (gradientIdeal (g t)) p)) := by
  have hf := ternary_degree hg t
  have hi := ternary_isolated hg t
  exact ⟨JacobianAlgebra.regular hf hi, JacobianAlgebra.isLocal hf hi,
    JacobianAlgebra.dimension hf hi, JacobianAlgebra.length hf hi,
    fun i => ⟨affine_jacobian hg hst i, chart_ideal hg hst i,
      chartProduct hg i hst, chartProduct_left hg hst i, chartProduct_right hg hst i⟩⟩

end NcCubic.Paper.Split
