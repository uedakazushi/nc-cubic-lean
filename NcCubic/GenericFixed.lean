/- The reduced projective parameter space for rank two on any fixed
smooth cubic, in the increasing exterior coordinates. -/
module
public import NcCubic.GenericTwo
public import NcCubic.GenericPlucker

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open AlgebraicGeometry CategoryTheory Geometry MvPolynomial Fermat
open Stacks.AlgebraicGeometry.ProjPolyChart
open JacobiEquations (Variables parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ}

theorem coordinate_nonzero (s : Variables N) : X s ∉ kernel N := by
  intro h
  have he : volume (unitFrame ℂ (sorted s)) (X s) = 0 := kernel_le _ h
  rw [← u_sorted,volume_u,plucker_unitFrame ℂ (sorted s)
    (Set.powersetCard.ofFinEmbEquiv.symm s).injective] at he
  exact one_ne_zero he

theorem exists_coord (hn : 3 ≤ N) : Nonempty (Variables N) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (Finset.univ : Finset (Fin N)).card by simpa)
  exact ⟨⟨s,hs⟩⟩

theorem integral (hn : 3 ≤ N) : IsIntegral (Join.scheme (grassmann N)) := by
  obtain ⟨s⟩ := exists_coord hn
  exact Join.integral_of_relevant _ s (coordinate_nonzero s)

def tensorAt (x : Variables N → ℂ) := parametersEquiv N ℂ ℂ (aeval x)

theorem dense_frames (hn : 3 ≤ N) (p : Param N)
    (h : ∀ x, kernel N ≤ RingHom.ker (aeval (R := ℂ) x).toRingHom → tensorAt x ≠ 0 →
      aeval x p = (0 : ℂ)) : p ∈ kernel N := by
  obtain ⟨s⟩ := exists_coord hn
  suffices p * X s ∈ kernel N from
    ((inferInstance : (kernel N).IsPrime).mem_or_mem this).resolve_right (coordinate_nonzero s)
  change pluckerMap N (p * X s) = 0
  apply MvPolynomial.funext
  intro w
  rw [← aeval_eq_eval,← AlgHom.comp_apply, map_zero]
  let x := (aeval w).comp (pluckerMap N)
  let y := fun i => x (X i)
  have hy : x = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  change x _ = _
  rw [hy,map_mul]
  by_cases hy' : tensorAt y = 0
  · have he : aeval (R := ℂ) y (X s) = (0 : ℂ) := by
      rw [← u_sorted,u_eval]
      change Geometry.KoszulCoordinates.coefficient _ (tensorAt y) = _
      rw [hy',map_zero]
    rw [he,mul_zero]
  · refine mul_eq_zero_of_left (h y ?_ hy') _
    rw [← hy]
    intro a ha
    change pluckerMap N a = 0 at ha
    change aeval w (pluckerMap N a) = (0 : ℂ)
    rw [ha,map_zero]

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
local notation "g" => ι ≫ projToSpecCoeff ℂ n
local notation "realize" => hypersurfaceExteriorBivectorEquiv ι hN F hne hF hi

def rankPoints : Set (Variables (n+1) → ℂ) :=
  {x | tensorAt x ≠ 0 ∧ BivectorSatisfiesJacobi g (realize (tensorAt x)) ∧
    Rank ι F hF hi (realize (tensorAt x)) 2}

theorem fixed_ideal :
    vanishingIdeal ℂ (rankPoints ι hN F hne hF hi) = (grassmann (n+1)).toIdeal := by
  apply le_antisymm
  · intro p hp
    refine dense_frames (by omega) p fun x hk hx => mem_vanishingIdeal_iff.mp hp x ⟨hx,?_⟩
    rw [rank_two_iff ι hN F hne hF hi (tensorAt x) hx]
    exact (field_points (aeval x)).mp hk
  · intro p hp
    apply mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx,hj,hr⟩
    exact (field_points (aeval x)).mpr
      ((rank_two_iff ι hN F hne hF hi _ hx).mp ⟨hj,hr⟩) hp

end NcCubic.Paper.Generic
