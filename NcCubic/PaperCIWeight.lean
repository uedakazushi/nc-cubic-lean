/- The coefficient of the adjunction form has weight 3 - s:
the Euler field contributes one, the bivector contributes two,
and the normal determinant contributes minus s. -/
module

public import NcCubic.PaperCILift

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction.Compatible
open LowTwist LowTwist.Variety
variable {r n p : ℕ} {Z : Variety r n} {f : Entries Z} (hf : Compatible f)
    (D : Orientation Z p)
include hf

theorem horizontal : Horizontal (hf.form D) := by
  intro s i hi
  obtain ⟨a,ha⟩ := Function.ne_iff.mp s.x.ne
  apply residue_eq (grad s.x).row (independent s.x) _ D
  intro W
  rw [← hf.form_spec D s a ha,density_horizontal _ _ _ _ _ _ hi,mul_zero]

theorem alternating : Skew (hf.form D) := by
  intro s π
  obtain ⟨a,ha⟩ := Function.ne_iff.mp s.x.ne
  apply residue_eq (grad s.x).row (independent s.x) _ D
  intro W
  rw [mul_smul_comm,← hf.form_spec D s a ha,← density_skew]
  exact (hf.form_spec D (s.perm π) a ha W).symm

theorem weight (s : Z.Args p) (t : ℂ) (ht : t ≠ 0) :
    t ^ excess Z * hf.form D (s.scale t ht) = t^3 * hf.form D s := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp s.x.ne
  have h : (scale s.x t ht).coord a ≠ 0 := mul_ne_zero ht ha
  have he : lift f (scale s.x t ht) a h = fun j k => t^2 * lift f s.x a ha j k := by
    ext j k
    rw [lift,lift,cEv_scale s.x ha h]
    change (t * _) ^ 2 * _ = _
    rw [mul_pow,mul_assoc]
  apply residue_eq (grad s.x).row (independent s.x) _ D
  intro W
  have hh := hf.form_spec D (s.scale t ht) a h W
  change density D W s.v (t • s.x.coord) (lift f (scale s.x t ht) a h) =
    (pairing (grad (scale s.x t ht)).row W).det * _ at hh
  rw [he,density_scale,hf.form_spec,pairing_scale] at hh
  rw [mul_left_comm,mul_left_comm _ (t ^ 3),← mul_assoc,← mul_assoc]
  rw [← hh,pow_succ t 2,← mul_assoc]

theorem nonpositive (hs : 3 ≤ excess Z) : Nonpositive (hf.form D) := by
  refine ⟨excess Z - 3,fun s t ht => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hs,hf.weight]

end NcCubic.Paper.Adjunction.Compatible
