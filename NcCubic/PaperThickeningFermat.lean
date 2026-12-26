/- The homogeneous ideals defining Δ, the Fermat cubic, and their intersection. -/
module

public import NcCubic.PaperThickeningSplit
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.FermatThickening
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k m : ℕ)

abbrev GradedIdeal := HomogeneousIdeal (homogeneousSubmodule (BlockIndex k m) ℂ)

/-- The Fermat equation on the center, with the harmless scalar removed. -/
def centralEquation : Central m := ∑ j, X j ^ 3

def fermat : Ambient k m :=
  C ((3 : ℂ)⁻¹) * ((∑ j : Fin m, X (.inr j) ^ 3) +
    ∑ i : Active k, X (.inl i) ^ 3)

theorem fermat_homogeneous : (fermat k m).IsHomogeneous 3 := by
  unfold fermat
  exact (isHomogeneous_C _ _).mul ((IsHomogeneous.sum _ _ _ fun _ _ =>
    (isHomogeneous_X _ _).pow 3).add (IsHomogeneous.sum _ _ _ fun _ _ =>
      (isHomogeneous_X _ _).pow 3))

theorem fermat_active (i : Active k) :
    pderiv (.inl i) (fermat k m) = X (.inl i) ^ 2 := by
  simp [fermat, pderiv_X, Pi.single_apply, mul_ite]
  rw [← mul_assoc, ← map_ofNat (C : ℂ →+* Ambient k m), ← map_mul,
    inv_mul_cancel₀ (by norm_num), map_one, one_mul]

theorem fermat_central (j : Fin m) :
    pderiv (.inr j) (fermat k m) = X (.inr j) ^ 2 := by
  simp [fermat, pderiv_X, Pi.single_apply, mul_ite]
  rw [← mul_assoc, ← map_ofNat (C : ℂ →+* Ambient k m), ← map_mul,
    inv_mul_cancel₀ (by norm_num), map_one, one_mul]

/-- Δ is cut out by the active partials. -/
def delta : GradedIdeal k m where
  toSubmodule := Ideal.span (Set.range fun i : Active k => pderiv (.inl i) (fermat k m))
  is_homogeneous' := Ideal.homogeneous_span _ _ <| by
    rintro x ⟨i, rfl⟩
    simp only [fermat_active]
    exact ⟨2, (mem_homogeneousSubmodule 2 _).mpr ((isHomogeneous_X _ _).pow 2)⟩

theorem delta_ideal : (delta k m).toIdeal = squareIdeal k m := by
  simp [delta, squareIdeal, fermat_active]

def hypersurface : GradedIdeal k m where
  toSubmodule := Ideal.span {fermat k m}
  is_homogeneous' := Ideal.homogeneous_span _ _ <| by
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨3, hx ▸ (mem_homogeneousSubmodule 3 _).mpr (fermat_homogeneous k m)⟩

/-- Scheme-theoretic intersection, obtained by adding the equation of X. -/
def onX : GradedIdeal k m := delta k m ⊔ hypersurface k m

def center : GradedIdeal k m where
  toSubmodule := centerIdeal k m
  is_homogeneous' := Ideal.homogeneous_span _ _ <| by
    rintro x ⟨i, rfl⟩
    exact ⟨1, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _)⟩

def centerOnX : GradedIdeal k m where
  toSubmodule := centerIdeal k m ⊔ Ideal.span {liftCenter k (centralEquation m)}
  is_homogeneous' := by
    apply Ideal.IsHomogeneous.sup (center k m).is_homogeneous'
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨3, (mem_homogeneousSubmodule 3 _).mpr ?_⟩
    have h : (centralEquation m).IsHomogeneous 3 :=
      IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).pow 3
    exact h.rename_isHomogeneous

theorem active_cubes_mem :
    ∑ i : Active k, (X (.inl i) : Ambient k m) ^ 3 ∈ squareIdeal k m := by
  apply Ideal.sum_mem
  intro i _
  rw [pow_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)

theorem fermat_mod_squares :
    Ideal.Quotient.mk (squareIdeal k m) (fermat k m) =
      Ideal.Quotient.mk _ (C ((3 : ℂ)⁻¹) * liftCenter k (centralEquation m)) := by
  rw [fermat, map_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (active_cubes_mem k m),
    add_zero, map_mul]
  simp [liftCenter, centralEquation]

theorem onX_ideal : (onX k m).toIdeal =
    squareIdeal k m ⊔ (Ideal.span {centralEquation m}).map (liftCenter k) := by
  change (delta k m).toIdeal ⊔ Ideal.span {fermat k m} = _
  rw [delta_ideal, Ideal.map_span, Set.image_singleton]
  let I := squareIdeal k m
  let G := liftCenter k (centralEquation m)
  let c := C ((3 : ℂ)⁻¹) (σ := BlockIndex k m)
  have hu : IsUnit c := (isUnit_iff_ne_zero.mpr (inv_ne_zero (by norm_num : (3 : ℂ) ≠ 0))).map C
  have he : fermat k m - c * G ∈ I := Ideal.Quotient.eq.mp (fermat_mod_squares k m)
  apply le_antisymm
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have h : c * G ∈ I ⊔ Ideal.span {G} :=
      Ideal.mul_mem_left _ c (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simpa only [sub_add_cancel] using Ideal.add_mem _ (Ideal.mem_sup_left he) h
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have h : fermat k m ∈ I ⊔ Ideal.span {fermat k m} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ h (Ideal.mem_sup_left he)

end NcCubic.Paper.FermatThickening
