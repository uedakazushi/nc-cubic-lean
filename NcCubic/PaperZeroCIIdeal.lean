/- Z is the projective scheme of the sum of the homogeneous ideals.
Its closed immersion has exactly the ideal sheaf used in pg-deg-support. -/
module

public import NcCubic.PaperSupport

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CriticalCover
open DegreeOneChart (dehom_of_mem)
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
open ProjectiveSpectrum.Proj (homogeneousIdealSheaf
  homogeneousIdealSheaf_ideal_basicOpen_eq_span_range)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

def zIdeal : GrIdeal (BlockIndex k m) :=
  deltaIdeal h ⊔ Degeneracy.homogeneousSpan (fun _ : Unit => total f)
    (fun _ => total_homogeneous f h.1)

theorem zIdeal_eq :
    (zIdeal h).toIdeal = (deltaIdeal h).toIdeal ⊔ Ideal.span {total f} := by
  change _ ⊔ Ideal.span (Set.range fun _ : Unit => total f) = _
  rw [Set.range_const]

theorem zProper : (zIdeal h).toIdeal ≠ ⊤ := by
  have he : (zIdeal h).toIdeal ≤ RingHom.ker (eval (0 : BlockIndex k m → ℂ)) := by
    rw [zIdeal_eq, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    constructor
    · change Ideal.span (Set.range (allGrad f)) ≤ _
      rw [Ideal.span_le,Set.range_subset_iff]
      intro i
      exact Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule
        (by decide : 0 < 2) ((total_quadrics h).1 i) |>
          (show Ideal.span (Set.range X) ≤ RingHom.ker (eval (0 : BlockIndex k m → ℂ)) by
            simp [Ideal.span_le,Set.range_subset_iff])
    · have hv : Ideal.span (Set.range X) ≤ RingHom.ker (eval (0 : BlockIndex k m → ℂ)) := by
        simp [Ideal.span_le,Set.range_subset_iff]
      exact hv (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule
        (by decide : 0 < 3) (total_homogeneous f h.1))
  exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) he

theorem z_sheaf : (embedding (zIdeal h)).ker = DegeneracySupport.residual h := by
  let v := Sum.elim (allGrad f) (fun _ : Unit => total f)
  let d := Sum.elim (fun _ : Fin k × Fin 3 => 2) (fun _ : Unit => 3)
  have hv : ∀ i, (v i).IsHomogeneous (d i) := by
    rintro (i | _)
    · exact (total_quadrics h).1 i
    · exact total_homogeneous f h.1
  have hv' (i) : v i ∈ Degeneracy.grading k m (d i • 1) := by
    rw [show d i • (1 : ℕ) = d i by simp]
    exact hv i
  have he : (zIdeal h).toIdeal = Ideal.span (Set.range v) := by
    rw [zIdeal_eq,show Set.range v = _ from Set.Sum.elim_range _ _, Ideal.span_union,Set.range_const]
    rfl
  change homogeneousIdealSheaf (Degeneracy.grading k m) (zIdeal h) = _
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top Degeneracy.chart Degeneracy.cover
  intro a
  have hchart : (homogeneousIdealSheaf (Degeneracy.grading k m) (zIdeal h)).ideal
      (Degeneracy.chart a) = Ideal.span (Set.range (Degeneracy.normalize a ∘ v)) := by
    refine (homogeneousIdealSheaf_ideal_basicOpen_eq_span_range (Degeneracy.grading k m)
      (zIdeal h) (isHomogeneous_X ℂ a) Nat.one_pos v d hv' he).trans ?_
    congr 2
    funext i
    rw [Function.comp_apply,Degeneracy.normalize,RingHom.comp_apply,
      dehom_of_mem (Degeneracy.grading k m) (s := X a) (isHomogeneous_X ℂ a)
        (n := d i) (a := v i) (hv i)]
    rfl
  change _ = (DegeneracySupport.hypersurface h).ideal (Degeneracy.chart a) ⊔
    (DegeneracySupport.delta h).ideal (Degeneracy.chart a)
  rw [hchart, DegeneracySupport.hypersurface, Degeneracy.cubicIdeal,
    DegeneracySupport.delta, Degeneracy.cut_chart, Degeneracy.cut_chart, sup_comm]
  apply eq_of_forall_ge_iff
  intro J
  simp only [Ideal.span_le,Set.range_subset_iff, sup_le_iff, Sum.forall, Function.comp_apply]
  rfl

end NcCubic.Paper.ResidualZero
