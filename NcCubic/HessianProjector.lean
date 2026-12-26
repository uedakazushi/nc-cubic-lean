/- Rank four on a cubic fourfold forces a rank-three idempotent
self-adjoint for the full linear system of cubic Hessians. -/
module
public import NcCubic.GenericTwo

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianProjector
open Module Matrix MvPolynomial CubicDifferential

variable {N : ℕ}
abbrev End (N : ℕ) := CoordinateSpace N →ₗ[ℂ] CoordinateSpace N

def Symmetrizes (F : CubicPolynomial N) (T : End N) : Prop :=
  ∀ p v w, hessianForm F p (T v) w = hessianForm F p v (T w)

variable (b : Basis (BlockIndex 2 0) ℂ (CoordinateSpace 6))

def includeFirst : CoordinateSpace 3 →ₗ[ℂ] CoordinateSpace 6 :=
  (Pi.basisFun ℂ (Fin 3)).constr ℂ fun j => b (.inl (0,j))

def first : CoordinateSpace 6 →ₗ[ℂ] CoordinateSpace 3 :=
  b.constr ℂ (Sum.elim (fun a => if a.1 = 0 then Pi.basisFun ℂ _ a.2 else 0) (fun _ => 0))

theorem retract : (first b).comp (includeFirst b) = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin 3)).ext
  intro i
  simp [includeFirst,first]

def proj : End 6 := (includeFirst b).comp (first b)

theorem proj_apply (s : Fin 2) (i : Fin 3) :
    proj b (b (.inl (s,i))) = if s = 0 then b (.inl (s,i)) else 0 := by
  by_cases h : s = 0
  · subst s
    simp [proj,first,includeFirst]
  · simp [proj,first,h]

theorem idem : (proj b).comp (proj b) = proj b := by
  simp only [proj,LinearMap.comp_assoc,← LinearMap.comp_assoc (first b) (includeFirst b),retract,
    LinearMap.id_comp]

theorem rank : finrank ℂ (proj b).range = 3 := by
  have hl : Function.LeftInverse (first b) (includeFirst b) := fun v => LinearMap.congr_fun (retract b) v
  have he : (proj b).range = (includeFirst b).range := by
    rw [proj,LinearMap.range_comp,LinearMap.range_eq_top.mpr hl.surjective,Submodule.map_top]
  rw [he,LinearMap.finrank_range_of_inj hl.injective]
  simp [CoordinateSpace]

theorem bilinear (F : CubicPolynomial 6) (P : Trivector 6) (hp : HasBlockTrivector P b)
    (hh : ∀ x, HessianCompatibility.Compatible P (hessianForm F x)) : Symmetrizes F (proj b) := by
  intro p
  let H := hessianForm F p
  have h (s t : Fin 2) (i j : Fin 3) :
      H (proj b (b (.inl (s,i)))) (b (.inl (t,j))) =
      H (b (.inl (s,i))) (proj b (b (.inl (t,j)))) := by
    rw [proj_apply,proj_apply]
    by_cases he : s = t
    · subst t
      split <;> simp
    · have hz : H (b (.inl (s,i))) (b (.inl (t,j))) = 0 :=
        BlockHessian.compatible_cross_zero P b hp _ (hh p) s t he i j
      split_ifs <;> simp [hz]
  have he : H.comp (proj b) LinearMap.id = H.comp LinearMap.id (proj b) := by
    apply b.ext
    rintro (⟨s,i⟩|a)
    · apply b.ext
      rintro (⟨t,j⟩|a)
      · exact h s t i j
      · exact Fin.elim0 a
    · exact Fin.elim0 a
  exact fun v w => LinearMap.congr_fun (LinearMap.congr_fun he v) w

def Hess (F : CubicPolynomial N) (p : CoordinateSpace N) :=
  Matrix.of (fun i j => eval p (pderiv i (pderiv j F)))

def Algebra (F : CubicPolynomial N) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {T | ∀ p, Hess F p * T = T.transpose * Hess F p}

theorem symmetric_matrix {F : CubicPolynomial N} {T : End N}
    (h : Symmetrizes F T) : T.toMatrix' ∈ Algebra F := by
  intro p
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have he := h p (Pi.single i 1) (Pi.single j 1)
  change hessian _ _ _ _ = hessian _ _ _ _ at he
  simpa [Hess,hessian,Pi.single_apply,LinearMap.toMatrix'_apply,mul_comm] using he.symm

theorem matrix_projector {F : CubicPolynomial 6} {P : Trivector 6}
    (hp : HasBlockTrivector P b) (hh : ∀ x, HessianCompatibility.Compatible P (hessianForm F x)) :
    ∃ T ∈ Algebra F, T * T = T ∧ T.rank = 3 := by
  refine ⟨(proj b).toMatrix',symmetric_matrix (bilinear b F P hp hh),?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,idem]
  · rw [Matrix.rank,← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
    exact rank b

theorem rank_four_data {F : CubicPolynomial 6} (hF : F.IsHomogeneous 3)
    (hg : HasIsolatedGradientZero F) (D : BlockData F) (h : D.k = 2) :
    ∃ T ∈ Algebra F, T*T = T ∧ T.rank = 3 := by
  have hm : D.m = 0 := by have := D.size_eq; omega
  obtain ⟨k,m,hk,he,b,f,hf,hs⟩ := D
  change k = 2 at h
  change m = 0 at hm
  subst k m
  let D : BlockData F := ⟨2,0,hk,he,b,f,hf,hs⟩
  exact matrix_projector b D.block
    ((CubicJacobi.jacobi_iff_hessians_compatible F D.tensor hF hg).mp
      (normalForm_satisfiesJacobi _ _ D.form))

open AlgebraicGeometry Geometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem rank_four {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient 5) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ 5)]
    {F : CubicPolynomial 6} (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin 6) ℂ) ι = Ideal.span {F})
    (π : AlgebraicBivector (ι ≫ projToSpecCoeff ℂ 5)) (hj : BivectorSatisfiesJacobi _ π)
    (hr : Generic.Rank ι F hF hi π 4) : ∃ T ∈ Algebra F, T*T = T ∧ T.rank = 3 := by
  have hn : π ≠ 0 := by
    rintro rfl
    obtain ⟨_,_,_,⟨x,hx,hd⟩,hh,_⟩ := hr
    obtain ⟨hz,h⟩ := hh x hx hd
    obtain ⟨i,hx'⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hz
    obtain ⟨p,a,ha⟩ := (h i hx' hx).2
    have he : BracketRank.matrix (ChartEvaluation.hypersurfacePairing F hF ι hi
        (algebraicBivectorBracket (ι ≫ projToSpecCoeff ℂ 5) 0) hx' hx) a a = 0 := by
      ext
      simp [BracketRank.matrix,ChartEvaluation.hypersurfacePairing]
    simp [he] at ha
  obtain ⟨D,hD⟩ := (normal 5 (by decide) Z ι F hne hF hi).1 π hn hj
  have hk := Generic.unique ι F hF hi π hr (Generic.of_display ι F hF hi hD)
  exact rank_four_data hF (ChartComparison.isolated_gradient_of_scheme_smooth ι F hF hne hi)
    D (by omega)

end NcCubic.Paper.HessianProjector
