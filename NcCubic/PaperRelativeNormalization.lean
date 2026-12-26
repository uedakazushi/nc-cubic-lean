/- Normalization leaves the actual exterior tensor unchanged. -/
module
public import NcCubic.PaperRelativeClearing

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations Geometry.KoszulCoordinates
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m) (M : Square N ℂ)

def coordinates (i : Slots e) : ℂ :=
  match i.2 with
  | none => scale e M i.1 - 1
  | some (a,j) => (scale e M i.1)⁻¹ * clearedColumn e M i.1 a j

def multipliers (j : Fin N) : ℂ := Sum.elim (fun p => scale e M p.1) (fun _ => 1) (e j)

def normalized : Square N ℂ := normalize e (coordinates e M)

theorem scale_ne (h : certificate e M ≠ 0) (s : Fin k) : scale e M s ≠ 0 := by
  intro he
  apply h
  rw [certificate,Finset.prod_eq_zero (Finset.mem_univ s) he,mul_zero]

theorem active_scaled (h : certificate e M ≠ 0) (s : Fin k) (a : Fin 3) (i : Fin N) :
    scale e M s * active e (normalized e M) s a i = clearedColumn e M s a i := by
  rw [normalized,active_normalize]
  by_cases hi : i ∈ Set.range (pivot e s)
  · obtain ⟨b,rfl⟩ := hi
    rw [entry_pivot,cleared_pivot]
    simp [coordinates]
  · rw [show entry e (coordinates e M) s a i = coordinates e M ⟨s,some (a,⟨i,hi⟩)⟩ from
      entry_outside e _ _ _ ⟨i,hi⟩]
    exact mul_inv_cancel_left₀ (scale_ne e M h s) _

theorem normalized_det (h : certificate e M ≠ 0) : (normalized e M).det ≠ 0 := by
  have he : normalized e M * Matrix.diagonal (multipliers e M) = cleared e M := by
    ext i j
    rw [Matrix.mul_diagonal,cleared,Matrix.of_apply,multipliers]
    generalize hj : e j = w
    cases w with
    | inl p =>
      have hp : pivot e p.1 p.2 = j := by rw [pivot,Prod.mk.eta,← hj,Equiv.symm_apply_apply]
      rw [Sum.elim_inl,Sum.elim_inl,mul_comm,← hp]
      exact active_scaled e M h _ _ _
    | inr u => simp [normalized,normalize,hj]
  intro hz
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,hz,zero_mul] at hd
  exact h (by rw [certificate,← hd,mul_zero,zero_mul])

theorem normalized_plucker (h : certificate e M ≠ 0) (s : Fin k) (i : Fermat.Triple N) :
    Fermat.plucker (active e (normalized e M) s) i = Fermat.plucker (active e M s) i := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (scale_ne e M h s))
  rw [← cleared_plucker]
  let B := Matrix.of fun a b => active e (normalized e M) s a (i b)
  have he : Matrix.of (fun a b => clearedColumn e M s a (i b)) = scale e M s • B :=
    Matrix.ext fun a b => (active_scaled e M h s a (i b)).symm
  rw [Fermat.plucker,Fermat.plucker,he,Matrix.det_smul,Fintype.card_fin]

theorem normalized_volume (h : certificate e M ≠ 0) :
    volume e (normalized e M) = volume e M := by
  apply ordered_injective
  funext i j k
  rw [ordered,ordered,volume_coefficient,volume_coefficient]
  exact Finset.sum_congr rfl fun s _ => normalized_plucker e M h s _

theorem chart_range (h : certificate e M ≠ 0) {F : CubicPolynomial N}
    (hF : F.IsHomogeneous 3) (hs : HasIsolatedGradientZero F) (hk : 1 ≤ k)
    (hp : poisson F (volume e M)) :
    ∃ x, atInput e (chart e) x = point F (volume e M) := by
  obtain ⟨b,hb⟩ := exists_frame e (normalized_det e M h)
  have he : volume e (columns e b) = volume e M := hb ▸ normalized_volume e M h
  obtain ⟨p,ht⟩ := (poisson_volume_iff e b hk hF hs).mp (by rw [he]; exact hp)
  refine ⟨input (coordinates e M) p,?_⟩
  have hv : value (chart e) (input (coordinates e M) p) = columns e b := by
    rw [value_chart,hb]
    rfl
  rw [atInput,cubic,hv,weights_input,ht,he]

end NcCubic.Paper.Relative
