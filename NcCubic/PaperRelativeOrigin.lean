/- Every point of the zero section is a specialization of the first
stratum, by varying one three-dimensional block over the affine line. -/
module
public import NcCubic.PaperRelativeDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations
variable {N m : ℕ} (e : Fin N ≃ BlockIndex 1 m) {F : CubicPolynomial N}

theorem one_frame (b : Frame N 1 m) (hF : F.IsHomogeneous 3)
    (hs : HasIsolatedGradientZero F) :
    point F (volume e (columns e b)) ∈ stratum N 1 := by
  have hh := PolynomialBlocks.decomposition_of_mixed_derivatives
    (by decide : 1 ≤ 1) _ (BlockHessian.homogeneous_in_basis hF b)
      (fun s t h => (h (Subsingleton.elim _ _)).elim)
  have hp : poisson F (volume e (columns e b)) := by
    rw [poisson_volume_iff e b le_rfl hF hs,substitute_iff,pack_range le_rfl]
    exact hh
  exact (point_stratum le_rfl ((volume_iff e b _).mp rfl)
    ((point_total _ hF).mpr ⟨hs,hp⟩) 1).mpr rfl

theorem volume_zero : volume e (0 : Square N ℂ) = 0 := by
  apply ordered_injective
  funext i j k
  rw [ordered,ordered,volume_coefficient,map_zero]
  exact Finset.sum_eq_zero fun _ _ => Fermat.plucker_zero_column _ _ 0 (fun _ => rfl)

abbrev Line := MvPolynomial Unit ℂ

def ray (F : CubicPolynomial N) : Ambient N →ₐ[ℂ] Line :=
  evaluate (map C F) (volume e ((X () : Line) • (1 : Square N Line)))

theorem ray_eval (x : Unit → ℂ) (p : Ambient N) :
    eval x (ray e F p) = evaluate F (volume e (x () • (1 : Square N ℂ))) p := by
  change (aeval x).comp (ray e F) p = _
  rw [ray,evaluate_base,volume_base,map_map]
  have hc : (aeval x).toRingHom.comp (C : ℂ →+* Line) = RingHom.id ℂ :=
    RingHom.ext (fun _ => aeval_C _ _)
  have he : (aeval x).toRingHom.mapMatrix ((X () : Line) • (1 : Square N Line)) =
      x () • (1 : Square N ℂ) := by
    ext i j
    simp [Matrix.one_apply,apply_ite (eval _)]
  erw [hc,map_id,he]

theorem point_zero (hN : 3 ≤ N) (hF : F.IsHomogeneous 3)
    (hs : HasIsolatedGradientZero F) : point F 0 ∈ closure (stratum N 1) := by
  let e := indices (show 3*1 ≤ N by omega)
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro p hp
  have he : (X () : Line) * ray e F p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,eval_X,ray_eval]
    by_cases h : x () = 0
    · rw [h,zero_mul]
    have hd : (x () • (1 : Square N ℂ)).det ≠ 0 := by
      rw [Matrix.det_smul,Matrix.det_one,mul_one]
      exact pow_ne_zero _ h
    obtain ⟨b,hb⟩ := exists_frame e hd
    rw [← hb]
    exact mul_eq_zero_of_right (x ()) ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hp _
      (one_frame e b hF hs))
  have hr := (mul_eq_zero.mp he).resolve_left (X_ne_zero _)
  have hz := ray_eval e (F := F) 0 p
  rw [hr,map_zero,Pi.zero_apply,zero_smul,volume_zero] at hz
  exact hz.symm

end NcCubic.Paper.Relative
