/- Exterior powers of finite projective modules are detected by
determinant pairings with tuples of linear functionals. -/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Module.Projective

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open exteriorPower
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : ℕ}

theorem pairing_map (f : M →ₗ[R] N) (l : Fin p → Module.Dual R N)
    (w : ⋀[R]^p M) :
    pairingDual R N p (ιMulti R p l) (exteriorPower.map p f w) =
      pairingDual R M p (ιMulti R p (fun i => (l i).comp f)) w := by
  have he : (pairingDual R N p (ιMulti R p l)).comp (exteriorPower.map p f) =
      pairingDual R M p (ιMulti R p (fun i => (l i).comp f)) := by
    apply LinearMap.ext_on (ιMulti_span R p M)
    rintro _ ⟨v,rfl⟩
    simp
  exact DFunLike.congr_fun he w

theorem pairing_detect [Module.Projective R M] [Module.Finite R M] (w : ⋀[R]^p M)
    (h : ∀ l : Fin p → Module.Dual R M, pairingDual R M p (ιMulti R p l) w = 0) :
    w = 0 := by
  obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  apply exteriorPower.map_injective f hs
  rw [map_zero]
  let b := Pi.basisFun R (Fin d)
  apply (Module.Basis.exteriorPower p b).repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply,basis_repr_apply,ιMultiDual,ιMulti_family,pairing_map]
  exact h _

end NcCubic.Paper.LowTwist
