/- Comparison of the locally closed rank conditions with the generic
rank of the actual Poisson bracket on a smooth projective cubic. -/
module
public import NcCubic.PaperRelativeComponents

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial CategoryTheory AlgebraicGeometry Geometry JacobiEquations
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
local notation "g" => ι ≫ projToSpecCoeff ℂ n
local notation "realize" => hypersurfaceExteriorBivectorEquiv ι hN F hne hF hi

theorem rank_normal (P : Exterior (n+1) ℂ) (hP : P ≠ 0)
    (hj : BivectorSatisfiesJacobi g (realize P)) :
    ∃ D : BlockData F, P = D.volume ∧
      Generic.Rank ι F hF hi (realize P) (2*D.k) := by
  obtain ⟨D,he⟩ := BlockData.of_form ((Generic.jacobi_iff ι hN F hne hF hi P hP).mp hj)
  have hr := hypersurfaceExteriorBivectorEquiv_standardRepresentative ι hN F hne hF hi P
  have hd := normalDisplay_of_standard ι hN F hne hF hi _ hj D (he ▸ hr)
  exact ⟨D,(exteriorTrivectorEquiv _).injective he,Generic.of_display ι F hF hi hd⟩

theorem point_stratum_iff_rank (P : Exterior (n+1) ℂ) (i : Index (n+1)) :
    point F P ∈ stratum (n+1) (count i) ↔ P ≠ 0 ∧
      BivectorSatisfiesJacobi g (realize P) ∧ Generic.Rank ι F hF hi (realize P) (2*count i) := by
  have hg := (ChartComparison.scheme_smooth_iff_isolated_gradient ι F hF hne hi).mp inferInstance
  have hj (hP : P ≠ 0) : BivectorSatisfiesJacobi g (realize P) ↔ point F P ∈ total (n+1) := by
    rw [Generic.jacobi_iff ι hN F hne hF hi P hP,point_total P hF,and_iff_right hg,
      poisson,theorem113_affine _ hN F _ hne hF hg
        ((map_ne_zero_iff _ (exteriorTrivectorEquiv _).injective).mpr hP)]
  constructor
  · intro hx
    have hn : P ≠ 0 := fun h => hx.2.2 (h ▸ zero_rank _)
    have hp := (hj hn).mpr hx.1
    obtain ⟨D,hd,hr⟩ := rank_normal ι hN F hne hF hi P hn hp
    have hb : HasBlockTrivector (exteriorTrivectorEquiv (n+1) P) D.basis := by
      rw [hd]
      exact D.block
    have he := (point_stratum D.positive hb hx.1 _).mp hx
    exact ⟨hn,hp,he ▸ hr⟩
  · rintro ⟨hn,hp,hr⟩
    obtain ⟨D,hd,hr'⟩ := rank_normal ι hN F hne hF hi P hn hp
    have hb : HasBlockTrivector (exteriorTrivectorEquiv (n+1) P) D.basis := by
      rw [hd]
      exact D.block
    exact (point_stratum D.positive hb ((hj hn).mp hp) _).mpr
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Generic.unique ι F hF hi _ hr' hr))

end NcCubic.Paper.Relative
