/- The image of a simultaneous symmetrizer of rank r lies in
the ambient Hessian rank ≤ r locus. For smooth cubic fourfolds
this supplies the reverse implication to the projector test. -/
module
public import NcCubic.PaperHessian

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianProjector
open Matrix Module CubicDifferential MvPolynomial
open HessianPlane (third RankFour ContainsPlane)
variable {N : ℕ} {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)

theorem hessian_mulVec (x y : CoordinateSpace N) (i : Fin N) :
    (Hess F x *ᵥ y) i = CubicDifferential.hessian F x (Pi.single i 1) y := by
  simp only [Hess,mulVec,dotProduct,of_apply,CubicDifferential.hessian,Pi.single_apply,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

include hF

theorem Hess_swap (x y : CoordinateSpace N) : Hess F x *ᵥ y = Hess F y *ᵥ x := by
  ext i
  rw [hessian_mulVec,hessian_mulVec]
  change third hF x _ y = third hF y _ x
  rw [show third hF x (Pi.single i 1) y = third hF x y (Pi.single i 1) from
    hessianForm_symm F x _ _, HessianPlane.swap hF x y]
  exact hessianForm_symm F _ _ _

variable {T : Matrix (Fin N) (Fin N) ℂ}

theorem symmetrizer_apply (hT : T ∈ Algebra F) (x : CoordinateSpace N) :
    Hess F (T *ᵥ x) = Hess F x * T := by
  apply Matrix.mulVec_injective
  funext y
  rw [Hess_swap hF,mulVec_mulVec,hT,hT x,← mulVec_mulVec,← mulVec_mulVec,Hess_swap hF y x]

theorem image_rank (hT : T ∈ Algebra F) :
    ∀ x ∈ T.mulVecLin.range, (Hess F x).rank ≤ T.rank := by
  rintro _ ⟨x,rfl⟩
  rw [mulVecLin_apply,symmetrizer_apply hF hT]
  exact rank_mul_le_right _ _

theorem image_plane (hT : T ∈ Algebra F) (hr : T.rank = 3) : ContainsPlane F := by
  refine ⟨T.mulVecLin.range,hr,fun x hx _ => ?_⟩
  exact (image_rank hF hT _ hx).trans_eq hr


omit hF
open AlgebraicGeometry Geometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

/-- To test for rank four it suffices to find any rank three simultaneous
symmetrizer. Existence of a rank three projector follows. -/
theorem rank_four_iff {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    {F : CubicPolynomial 6} (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme (homogeneousSubmodule (Fin 6) ℂ) ι =
      Ideal.span {F}) :
    (RankFour ι F hF hi ↔ ∃ T ∈ Algebra F, T*T = T ∧ T.rank = 3) ∧
    (RankFour ι F hF hi ↔ ∃ T ∈ Algebra F, T.rank = 3) := by
  have ha : RankFour ι F hF hi → ∃ T ∈ Algebra F, T*T = T ∧ T.rank = 3 := by
    rintro ⟨π,hj,hr⟩
    exact rank_four ι hne hF hi π hj hr
  have hb : (∃ T ∈ Algebra F, T*T = T ∧ T.rank = 3) → ∃ T ∈ Algebra F, T.rank = 3 := by
    rintro ⟨T,ht,_,hr⟩
    exact ⟨T,ht,hr⟩
  have hc : (∃ T ∈ Algebra F, T.rank = 3) → RankFour ι F hF hi := by
    rintro ⟨T,ht,hr⟩
    obtain ⟨hrk,hsep,_⟩ := Paper.hessian ι F hne hF hi
    exact hrk.mpr (hsep.mpr (image_plane hF ht hr))
  exact ⟨⟨ha,hc ∘ hb⟩,⟨hb ∘ ha,hc⟩⟩

end NcCubic.Paper.HessianProjector
