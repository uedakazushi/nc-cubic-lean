/- Two disjoint nonempty opens on the projective Hessian. -/
module
public import NcCubic.HessianDet
public import NcCubic.JoinProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianExample
open MvPolynomial AlgebraicGeometry Geometry.CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev H := equationIdeal polynomialMatrix.det homogeneous_det

theorem on_open (a b : ℂ) (h : a*b = 0) (g : R) (hg : eval (sample a b) g ≠ 0) :
    (Set.range (Join.inclusion H) ∩
      (Proj.basicOpen (homogeneousSubmodule (Fin 6) ℂ) g : Set _)).Nonempty := by
  let M := RingHom.ker (eval (sample a b))
  let K := M.homogeneousCore (homogeneousSubmodule (Fin 6) ℂ)
  have hk : K.toIdeal.IsPrime :=
    (show M.IsPrime from RingHom.ker_isPrime _).homogeneousCore
  have hx : ¬ HomogeneousIdeal.irrelevant _ ≤ K := by
    intro he
    have hm : X 2 ∈ M := Ideal.toIdeal_homogeneousCore_le _ M
      (he (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
        (show X (2:Fin 6) ∈ homogeneousSubmodule (Fin 6) ℂ 1 from isHomogeneous_X _ _)))
    change eval (sample a b) (X 2) = 0 at hm
    norm_num [sample] at hm
  let p : ProjectiveSpectrum (homogeneousSubmodule (Fin 6) ℂ) := ⟨K,hk,hx⟩
  refine ⟨p,(Join.image_iff H p).mpr ?_,(Proj.mem_basicOpen _ _ _).mpr ?_⟩
  · apply (Ideal.span_singleton_le_iff_mem K.toIdeal).mpr
    apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      (𝒜 := homogeneousSubmodule (Fin 6) ℂ) (I := M) ⟨6,homogeneous_det⟩
    change eval (sample a b) polynomialMatrix.det = 0
    rw [determinant,map_mul,map_mul,map_mul,eval_last]
    simp [sample,← mul_assoc,h]
  · exact fun he => hg (Ideal.toIdeal_homogeneousCore_le _ M he)

theorem reducible : ¬ PreirreducibleSpace (Join.scheme H) := by
  intro hi
  have hir : IsPreirreducible (Set.range (Join.inclusion H)) := by
    simpa only [Set.image_univ] using hi.isPreirreducible_univ.image (Join.inclusion H)
      (Join.inclusion H).continuous.continuousOn
  have h₀ := on_open 1 0 (by simp) (X 0) (by simp [sample])
  have h₁ := on_open 0 1 (by simp) (X 1 * last.det) (by rw [map_mul,eval_last]; norm_num [sample])
  obtain ⟨p,hp,hu,hv⟩ := hir _ _ (Proj.basicOpen _ _).isOpen (Proj.basicOpen _ _).isOpen h₀ h₁
  have he : polynomialMatrix.det ∈ p.asHomogeneousIdeal.toIdeal :=
    (Join.image_iff H p).mp hp (Ideal.mem_span_singleton_self _)
  rw [determinant] at he
  have hc : IsUnit (6^6:R) := by
    simpa only [map_pow,map_ofNat] using (isUnit_iff_ne_zero.mpr (show (6:ℂ)^6 ≠ 0 by norm_num)).map
      (C : ℂ →+* R)
  have hn := p.isPrime.ne_top
  have hm := (p.isPrime.mem_or_mem he).resolve_left fun ha =>
    hn (p.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem ha hc)
  exact (p.isPrime.mem_or_mem hm).elim ((Proj.mem_basicOpen _ _ _).mp hu)
    ((Proj.mem_basicOpen _ _ _).mp hv)
end NcCubic.Paper.HessianExample
