/- Projective Jacobian criterion, sufficient direction. On xₐ = 1,
the differential of the slice adds a row independent of the homogeneous
rows because its pairing with the Euler vector is 1. -/
module

public import NcCubic.PaperZeroCIAffine
public import NcCubic.PaperZeroCISmooth

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry
open CriticalCover (GrIdeal)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ ι : Type} [Fintype σ] [Fintype ι] (g : ι → MvPolynomial σ ℂ)

def ProjectiveCondition : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (φ : MvPolynomial σ ℂ →ₐ[ℂ] L),
    (∃ a, φ (X a) ≠ 0) → (∀ i, φ (g i) = 0) → FullRank g φ

def sliceForms (a : σ) := Sum.elim g (fun _ : Unit => X a - 1)

omit [Fintype σ] [Fintype ι] in
theorem slice_span (I : GrIdeal σ) (he : I.toIdeal = Ideal.span (Set.range g)) (a : σ) :
    Ideal.span (Set.range (sliceForms g a)) = slice I a := by
  rw [sliceForms,Set.Sum.elim_range, Ideal.span_union, Set.range_const, slice,he]

theorem euler_pair {L : Type} [Field L] [Algebra ℂ L] (φ : MvPolynomial σ ℂ →ₐ[ℂ] L)
    (G : MvPolynomial σ ℂ) {d : ℕ} (hd : G.IsHomogeneous d) (hg : φ G = 0) (c : L) :
    ∑ i, φ (X i) * (c * φ (pderiv i G)) = 0 := by
  have he : ∑ i, φ (X i) * φ (pderiv i G) = 0 := by
    simpa only [map_sum, map_mul, map_nsmul,hg,smul_zero] using congrArg φ hd.sum_X_mul_pderiv
  simp_rw [mul_left_comm _ c]
  rw [← Finset.mul_sum,he,mul_zero]

theorem chart_condition (hh : ∀ i, ∃ d, (g i).IsHomogeneous d)
    (h : ProjectiveCondition g) (a : σ) : AffineCondition (sliceForms g a) := by
  classical
  intro L _ _ φ hz c hc
  have hφ : φ (X a) = 1 := by
    have he : φ (X a - 1) = 0 := hz (.inr ())
    rwa [map_sub,map_one,sub_eq_zero] at he
  have hg (i : ι) : φ (g i) = 0 := hz (.inl i)
  have hs : ∑ i, φ (X i) * ∑ j, c j * φ (pderiv i (sliceForms g a j)) = 0 := by
    simp [hc]
  simp_rw [Finset.mul_sum] at hs
  rw [Finset.sum_comm,Fintype.sum_sum_type] at hs
  have hzero (j : ι) : ∑ i, φ (X i) *
      (c (.inl j) * φ (pderiv i (sliceForms g a (.inl j)))) = 0 := by
    obtain ⟨d,hd⟩ := hh j
    exact euler_pair φ _ hd (hg j) _
  have hz' : c (.inr ()) = 0 := by
    simp only [hzero, Finset.sum_const_zero, zero_add, Fintype.sum_unique] at hs
    simpa [sliceForms,pderiv_X, Pi.single_apply,hφ] using hs
  rintro (i | ⟨⟩)
  · refine h L φ ⟨a,by rw [hφ]; exact one_ne_zero⟩ hg (fun j => c (.inl j)) ?_ i
    intro b
    simpa [Fintype.sum_sum_type,sliceForms,hz'] using hc b
  · exact hz'

theorem projective_smooth (I : GrIdeal σ) (he : I.toIdeal = Ideal.span (Set.range g))
    (hh : ∀ i, ∃ d, (g i).IsHomogeneous d) (h : ProjectiveCondition g) :
    Smooth (structureMap I) := by
  apply smooth_of_slices
  intro a
  rw [← slice_span g I he]
  exact affine_smooth _ (chart_condition g hh h a)

end NcCubic.Paper.ResidualZero
