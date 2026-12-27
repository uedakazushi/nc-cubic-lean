/- Change of coordinates for the ideal sheaf of the input cubic.
The comparison uses maps of graded quotients in both directions,
so also applies when the number of blocks is zero. -/
module
public import NcCubic.PaperFibresOriginal
public import NcCubic.DegeneracySheaf
public import NcCubic.Geometry.ProjectiveSectionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.BondalRatio
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open Fibres.Weighted.Coordinates CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem kernel_of_square {X Y S T : Scheme} (i : X ⟶ S) (j : Y ⟶ T)
    (e : T ≅ S) (f : Y ⟶ X) (g : X ⟶ Y)
    (hf : f ≫ i = j ≫ e.hom) (hg : g ≫ j = i ≫ e.inv) :
    (i ≫ e.inv).ker = j.ker := by
  refine le_antisymm ?_ ?_
  · have ht := Scheme.Hom.le_ker_comp f (i ≫ e.inv)
    rw [← Category.assoc,hf,Category.assoc,Iso.hom_inv_id,Category.comp_id] at ht
    exact ht
  · rw [← hg]
    exact Scheme.Hom.le_ker_comp g j

/-- The scheme-theoretic image of the original immersion in adapted
coordinates is cut out by the transformed cubic, with its full ideal sheaf. -/
theorem adapted_kernel {n k m : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient (n+1))
    [IsClosedImmersion ι] {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
    (h : (polynomialInBasis F b).IsHomogeneous 3) :
    (ι ≫ (ambientIso b).inv).ker = Degeneracy.cubicIdeal h := by
  obtain ⟨v,hv⟩ := input_iso ι hF hideal
  rw [← Scheme.Hom.ker_comp_of_isIso v.hom,← Category.assoc,hv]
  let I := equationIdeal F hF
  let J := Degeneracy.homogeneousSpan (fun _ : Unit => polynomialInBasis F b) (fun _ => h)
  have hJ : J.toIdeal = Ideal.span {polynomialInBasis F b} := by
    change Ideal.span (Set.range fun _ : Unit => polynomialInBasis F b) = _
    simp
  have hf : I.toIdeal ≤ J.toIdeal.comap (forward b).toRingHom := by
    rw [hJ]
    change Ideal.span {F} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton_self (polynomialInBasis F b)
  have hg : J.toIdeal ≤ I.toIdeal.comap (backward b).toRingHom := by
    rw [hJ,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap]
    change backward b (forward b F) ∈ Ideal.span {F}
    rw [cancel]
    exact Ideal.mem_span_singleton_self _
  exact kernel_of_square (Join.inclusion I) (Join.inclusion J) (ambientIso b)
    (induce _ hf (onto_forward b)) (induce _ hg (onto_backward b))
    (induce_inclusion _ hf (onto_forward b)) (induce_inclusion _ hg (onto_backward b))

end NcCubic.Paper.BondalRatio
