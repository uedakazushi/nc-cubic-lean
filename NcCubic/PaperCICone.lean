/- A quadratic Poisson bracket on the polynomial ring preserving
the homogeneous complete-intersection ideal. The chosen chart
coordinate is central and a specified entry is nonzero on that chart. -/
module
public import NcCubic.PaperCIChoice
public import NcCubic.PaperCIHomogeneous
public import NcCubic.PaperCIConormal

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial Matrix LowTwist LowTwist.Variety
open Adjunction (excess)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} (Z : Variety r n)

structure Solution where
  q : Idx r → Idx r → S r
  hom : ∀ i j, (q i j).IsHomogeneous 2
  skew : ∀ i j, q j i = -q i j
  poisson : SatisfiesJacobi (bracketFromCoefficients q)
  stable : ∀ f g, g ∈ Z.ideal.toIdeal → bracketFromCoefficients q f g ∈ Z.ideal.toIdeal
  x : Z.Point
  a : Idx r
  j : Idx r
  k : Idx r
  chart : x.coord a ≠ 0
  casimir : ∀ l, q a l = 0
  nonzero : eval x.coord (q j k) ≠ 0

theorem stable (d : L Z.Index → Idx r) (c f g : S r) (hg : g ∈ Z.ideal.toIdeal) :
    bracketFromCoefficients (coefficients (induced Z.F d c)) f g ∈ Z.ideal.toIdeal := by
  rw [from_coefficients]
  let B := induced Z.F d c
  rw [← Z.presentation.ideal] at hg ⊢
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    rw [B.skew,central,neg_zero]
    exact Ideal.zero_mem _
  | zero =>
    rw [zero_right]
    exact Ideal.zero_mem _
  | add a b _ _ ha hb =>
    rw [B.add_right]
    exact Ideal.add_mem _ ha hb
  | smul a g hg ih =>
    rw [smul_eq_mul,B.mul_right]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ ih)

theorem solution (hn : 3 ≤ n) (hs : excess Z ≤ 2) : Nonempty (Solution Z) := by
  obtain ⟨x⟩ := hasPoint Z
  obtain ⟨e,he⟩ := exists_minor x
  obtain ⟨a,ha,hia⟩ := radial_outside x e he
  obtain ⟨j,hj,haj⟩ := extend_pair e hia (by
    simp only [Idx,Variety.Index,Fintype.card_fin]
    have := Z.dimensions
    omega)
  let d : L Z.Index → Idx r := Sum.elim e j
  let c : S r := X a ^ (2 - excess Z)
  let B := induced Z.F d c
  have hm : (minorMatrix Z.jac e).det ≠ 0 := fun h => he (by rw [h,map_zero])
  refine ⟨⟨coefficients B,?_,coefficients_skew B,jacobi Z.F c e j hm,stable Z d c,
    x,a,d (.inr 0),d (.inr 1),ha,fun l => unused Z.F d c haj (X l),?_⟩⟩
  · intro i k
    have h := homogeneous Z.F d c Z.d (fun l => (Z.presentation.homogeneous l).2)
      (2 - excess Z) (by simpa [c] using (isHomogeneous_X ℂ a).pow (2 - excess Z)) i k
    change (coefficients B i k).IsHomogeneous (2 - excess Z + excess Z) at h
    rwa [Nat.sub_add_cancel hs] at h
  · rw [selected Z.F d c hj,map_mul]
    refine mul_ne_zero ?_ he
    rw [show c = X a ^ (2 - excess Z) from rfl,map_pow,eval_X]
    exact pow_ne_zero _ ha

end NcCubic.Paper.CIJacobian
