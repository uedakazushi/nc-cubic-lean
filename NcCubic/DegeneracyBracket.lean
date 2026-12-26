/- Identify the exterior tensor with the block bracket, also after projection. -/
module
public import NcCubic.DegeneracyCharts
public import NcCubic.BlockContraction
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open MvPolynomial BlockRank Module ExteriorAlgebra JacobianBlocks

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def evaluate (α β : Dual R M) (q : Ext R M) : R :=
  algebraMapInv (contract β (contract α q))

theorem evaluate_project (x : M) (e α β : Dual R M) (q : Ext R M) :
    evaluate α β (map (project x e) q) =
      evaluate α β q - α x * evaluate e β q + β x * evaluate e α q := by
  have hz : algebraMapInv (ι R x) = 0 := by simp [algebraMapInv]
  simp only [evaluate, map_project, map_sub, contract_mul, map_smul, map_mul,
    smul_eq_mul, hz, zero_mul, sub_zero]
  ring

theorem evaluate_biv (α β : Dual R M) (v : Fin 3 → M) (a : Fin 3 → R) :
    evaluate α β (biv v a) =
      a 0 * (α (v 1) * β (v 2) - α (v 2) * β (v 1)) +
      a 1 * (α (v 2) * β (v 0) - α (v 0) * β (v 2)) +
      a 2 * (α (v 0) * β (v 1) - α (v 1) * β (v 0)) := by
  simp [evaluate, biv, contract_pair, contract_single]

variable {k m : ℕ} (φ : Poly k m →+* R) {F : Poly k m} {f : Potentials k m}

theorem partials_eq (hsum : F = ∑ t, part f t) (s : Fin k) (i : Fin 3) :
    partials F s i = pderiv (.inl (s,i)) (part f s) := by
  rw [partials, hsum]
  exact pderiv_block_sum f s i

theorem raw_bracket (hsum : F = ∑ t, part f t) (g h : Poly k m) :
    evaluate (differential φ g) (differential φ h) (raw φ F) = φ (blockBracket f g h) := by
  simp only [raw, sumBiv, evaluate, blockBracket, sumBracket, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← evaluate, evaluate_biv]
  simp only [differential_active, values, partials_eq hsum]
  simp only [partials, part,
    Jacobian.bracket, map_add, map_sub, map_mul]

theorem differential_X (b : BlockIndex k m) :
    differential φ (X b) = chartCovector b := by
  apply LinearMap.ext
  intro v
  rw [differential_apply, Finset.sum_eq_single b]
  · simp [chartCovector]
  · intro c _ hc
    simp [pderiv_X, hc.symm]
  · simp

theorem raw_coordinate (hsum : F = ∑ t, part f t) (b c : BlockIndex k m) :
    evaluate (chartCovector b) (chartCovector c) (raw φ F) = φ (blockBracket f (X b) (X c)) := by
  rw [← differential_X φ, ← differential_X φ, raw_bracket φ hsum]

theorem ratio_bracket (hsum : F = ∑ t, part f t) (a : BlockIndex k m)
    (ha : coords φ a = 1) (b c : BlockIndex k m) :
    evaluate (chartCovector b) (chartCovector c)
      (map (LinearMap.ker (chartCovector (R := R) a)).subtype (ambientTensor φ a ha F)) =
      φ (X a * blockBracket f (X b) (X c) - X b * blockBracket f (X a) (X c) +
        X c * blockBracket f (X a) (X b)) := by
  rw [chart_inclusion, evaluate_project, raw_coordinate φ hsum, raw_coordinate φ hsum,
    raw_coordinate φ hsum]
  change φ (X a) = 1 at ha
  simp only [map_add, map_sub, map_mul, ha, one_mul]
  rfl


/-- Euler's identity in one block, keeping the shared variables. -/
theorem radial_euler (hf : ∀ t, (f t).IsHomogeneous 3) (hsum : F = ∑ t, part f t)
    (s : Fin k) : radial (partials F) X s =
      3 * part f s - ∑ a : Fin m, X (.inr a) * pderiv (.inr a) (part f s) := by
  have hh : (part f s).IsHomogeneous 3 := (hf s).rename_isHomogeneous
  have he := hh.sum_X_mul_pderiv
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single s] at he
  · apply eq_sub_of_add_eq
    simpa only [radial, partials_eq hsum, nsmul_eq_mul, Nat.cast_ofNat] using he
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro i _
    rw [show pderiv (Sum.inl (t,i)) (part f s) = 0 from
      block_independent t s ht i (f s), mul_zero]
  · simp

end NcCubic.Degeneracy
