/- Euler contraction of a tuple of logarithmic weights and differentials.
A common change of the connection adds the same one-form times each
Euler coefficient. The Koszul splitting proves invariance over arbitrary
rings and in every degree, including degree zero. -/
module
public import StacksFrontier.LinearAlgebra.ExteriorPower.Koszul

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open exteriorPower

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {p : ℕ}

def eulerWedge (v : Fin (p+1) → M × R) : ⋀[R]^p M :=
  exteriorPower.map p (LinearMap.fst R M R)
    (contraction (LinearMap.snd R M R) p (ιMulti R (p+1) v))

theorem eulerWedge_expand (v : Fin (p+1) → M × R) :
    eulerWedge v =
      ∑ i : Fin (p+1), (-1 : ℤ) ^ (i : ℕ) • (v i).2 • ιMulti R p (fun j => (v (i.succAbove j)).1) := by
  rw [eulerWedge,contraction_ιMulti,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_smul,map_apply_ιMulti]
  rfl

theorem eulerWedge_mul (c : Fin (p+1) → R) (v : Fin (p+1) → M × R) :
    eulerWedge (fun i => c i • v i) = (∏ i, c i) • eulerWedge v := by
  rw [eulerWedge,AlternatingMap.map_smul_univ,map_smul,map_smul]
  rfl

/-- Contraction by the last projection lands in the exterior power
of the first summand. -/
theorem horizontal (w : ⋀[R]^(p+1) (M × R)) :
    ∃ z : ⋀[R]^p M, contraction (LinearMap.snd R M R) p w =
      exteriorPower.map p (LinearMap.inl R M R) z := by
  obtain ⟨⟨u,z⟩,rfl⟩ := (prodRightEquiv R M p).symm.surjective w
  have h : LinearMap.snd R M R ∘ₗ LinearMap.inl R M R = 0 :=
    LinearMap.ext fun _ => rfl
  refine ⟨z,?_⟩
  rw [prodRightEquiv_symm_apply,map_add,← LinearMap.comp_apply,
    contraction_comp_map _ _ h,LinearMap.zero_apply,zero_add]
  exact LinearMap.congr_fun (contraction_comp_wedgeLeft_comp_map
    (LinearMap.snd R M R) (LinearMap.inl R M R) ((0,1) : M × R) rfl h p) z

def shear (s : M) : M × R →ₗ[R] M :=
  LinearMap.fst R M R + (LinearMap.snd R M R).smulRight s

theorem eulerWedge_shear (s : M) (v : Fin (p+1) → M × R) :
    eulerWedge (fun i => ((v i).1 + (v i).2 • s, (v i).2)) = eulerWedge v := by
  have hmap : shear (R := R) s ∘ₗ LinearMap.inl R M R =
      LinearMap.fst R M R ∘ₗ LinearMap.inl R M R := by
    ext x
    simp [shear]
  have he : eulerWedge (fun i => ((v i).1 + (v i).2 • s, (v i).2)) =
      exteriorPower.map p (shear s)
        (contraction (LinearMap.snd R M R) p (ιMulti R (p+1) v)) := by
    rw [eulerWedge_expand,contraction_ιMulti,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul,map_smul,map_apply_ιMulti]
    rfl
  obtain ⟨z,hz⟩ := horizontal (R := R) (M := M) (ιMulti R (p+1) v)
  rw [he,eulerWedge,hz,← LinearMap.comp_apply,← exteriorPower.map_comp,hmap,
    exteriorPower.map_comp,LinearMap.comp_apply]

end NcCubic.Paper.Log.Sections
