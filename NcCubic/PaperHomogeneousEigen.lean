/- Over an algebraically closed field, a linear operator on a finite
dimensional vector space has an eigenvector modulo any proper subspace.
The subspace need not be invariant: take a linear section and project back. -/
module
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous

theorem eigen_mod {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (W : Submodule ℂ V) {x : V} (hx : x ∉ W) :
    ∃ (y : V) (c : ℂ), y ∉ W ∧ T y - c • y ∈ W := by
  let q := W.mkQ
  have he (a : V) : q a = 0 ↔ a ∈ W := Submodule.Quotient.mk_eq_zero _
  have : Nontrivial (V ⧸ W) := ⟨⟨q x,0,fun h => hx ((he x).mp h)⟩⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  let F : Module.End ℂ (V ⧸ W) := q.comp (T.comp s)
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨z,hz⟩ := hc.exists_hasEigenvector
  have hs' : q (s z) = z := LinearMap.congr_fun hs z
  refine ⟨s z,c, fun h => hz.2 (hs'.symm.trans ((he _).mpr h)), (he _).mp ?_⟩
  rw [map_sub,map_smul,hs',sub_eq_zero]
  exact hz.apply_eq_smul

end NcCubic.Paper.Homogeneous
