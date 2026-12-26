/- Exterior powers on a standard chart and its hypersurface. -/
module
public import NcCubic.ExteriorRecursion
public import NcCubic.EulerProjection

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open Module ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem contract_single (d : Dual R M) (v : M) :
    contract d (ι R v) = algebraMap R _ (d v) := CliffordAlgebra.contractLeft_ι _ _ _

theorem contract_pair (d : Dual R M) (v w : M) :
    contract d (ι R v * ι R w) = d v • ι R w - d w • ι R v := by
  rw [contract_mul, contract_single, ← Algebra.commutes, ← Algebra.smul_def]

theorem contract_biv_self (d : Dual R M) (v : Fin 3 → M) (a : Fin 3 → R)
    (h : ∀ i, d (v i) = a i) : contract d (biv v a) = 0 := by
  simp only [biv, map_add, map_smul, contract_pair, h, smul_sub, smul_smul,
    mul_comm (a 2) (a 1), mul_comm (a 2) (a 0), mul_comm (a 1) (a 0)]
  abel

/-- Tangent vectors in the chart e = 1 are annihilated by e.
On the hypersurface they are also killed by its differential d. -/
abbrev tangent (e d : Dual R M) := LinearMap.ker e ⊓ LinearMap.ker d

variable (x : M) (e d : Dual R M) (w : M)
    (he : e x = 1) (hd : d x = 0) (hw : d w = 1)

include he hd hw in
theorem tangent_mem (v : M) :
    project x e (project w d v) ∈ tangent e d := by
  constructor
  · change e (project x e (project w d v)) = 0
    rw [project_apply]
    simp only [map_sub, map_smul, smul_eq_mul, he, mul_one, sub_self]
  · change d (project x e (project w d v)) = 0
    rw [project_apply, project_apply]
    simp only [map_sub, map_smul, smul_eq_mul, hw, hd, mul_zero, mul_one, sub_self]

/-- A retraction onto the chart tangent module, over any test ring. -/
def retract (he : e x = 1) (hd : d x = 0) (hw : d w = 1) : M →ₗ[R] tangent e d :=
  ((project x e).comp (project w d)).codRestrict _ (tangent_mem x e d w he hd hw)

theorem retract_left (he : e x = 1) (hd : d x = 0) (hw : d w = 1) :
    Function.LeftInverse (retract x e d w he hd hw) (tangent e d).subtype := by
  intro v
  apply Subtype.ext
  change project x e (project w d v.val) = v.val
  rw [project_apply, project_apply, show d v.val = 0 from v.property.2, zero_smul, sub_zero,
    show e v.val = 0 from v.property.1, zero_smul, sub_zero]

/-- The restricted tensor pushes forward to precisely the projected one.
This also proves independence from the choice of normal vector. -/
theorem push_retract (he : e x = 1) (hd : d x = 0) (hw : d w = 1)
    {z : Ext R M} (hz : contract d z = 0) :
    map (tangent e d).subtype (map (retract x e d w he hd hw) z) = map (project x e) z := by
  rw [← AlgHom.comp_apply, map_comp_map]
  change map ((project x e).comp (project w d)) z = _
  rw [← map_comp_map, AlgHom.comp_apply, map_project w d, hz, mul_zero, sub_zero]

theorem retract_zero_iff (he : e x = 1) (hd : d x = 0) (hw : d w = 1)
    {z : Ext R M} (hz : contract d z = 0) (j : ℕ) :
    (map (retract x e d w he hd hw) z)^j = 0 ↔ ι R x * z^j = 0 := by
  have hi := map_injective_of_leftInverse _ _ (retract_left x e d w he hd hw)
  rw [← hi.eq_iff, map_zero, map_pow, push_retract _ _ _ _ _ _ _ hz, project_pow_zero_iff x e he]

variable {k m : ℕ}

theorem tangent_sum (A : Array k R) (d : Dual R (Point k m R))
    (h : ∀ s i, d (direction s i) = A s i) (S : Finset (Fin k)) :
    contract d (sumBiv m A S) = 0 := by
  rw [sumBiv, map_sum]
  exact Finset.sum_eq_zero fun s _ => contract_biv_self d _ _ (h s)

theorem nat_units (R : Type*) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    IsUnit ((↑(n+1)) : R) := by
  have h : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simpa using (isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ R)

variable [Algebra ℂ R] (A : Array k R) (y : Point k m R) (φ : Dual R (Point k m R))

theorem ambient_vanishing (hy : φ y = 1) (j : ℕ) :
    (map (project y φ) (sumBiv m A Finset.univ))^j = 0 ↔ conditions A Finset.univ j y := by
  rw [project_pow_zero_iff y φ hy, euler_criterion A _ _ y (nat_units R)]

theorem tangent_vanishing (δ : Dual R (Point k m R)) (normal : Point k m R)
    (hy : φ y = 1) (hδ : δ y = 0) (hn : δ normal = 1)
    (h : ∀ s i, δ (direction s i) = A s i) (j : ℕ) :
    (map (retract y φ δ normal hy hδ hn) (sumBiv m A Finset.univ))^j = 0 ↔
      conditions A Finset.univ j y := by
  rw [retract_zero_iff _ _ _ _ _ _ _ (tangent_sum A δ h _), euler_criterion A _ _ y (nat_units R)]

end NcCubic.Degeneracy
