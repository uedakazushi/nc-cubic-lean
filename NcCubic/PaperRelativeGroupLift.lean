/- A mixed coefficient which is a unit supplies a normalized lift
to GL × Gₘ. In particular these lifts exist over arbitrary local
algebras, with nilpotents allowed. -/
module
public import NcCubic.PaperRelativeGroupIdentities
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
variable {x : Tuple N A} (h : IsPoint x) {i j : Entry N}

include h

theorem IsPoint.liftMatrix (u : Aˣ) (hu : mixed x i j = ↑u) :
    ∃ g : GLN N A, (∀ a b, g.val a b = mixed x (a,b) j * ↑u⁻¹) ∧
      ∀ a b, (g⁻¹).val a b = mixed x i (b,a) := by
  have hm (a b : Entry N) : mixed x a j * ↑u⁻¹ * mixed x i b = mixed x a b := by
    rw [mul_right_comm,h.rankOne i j,hu,mul_right_comm,Units.mul_inv,one_mul]
  let g : Matrix (Fin N) (Fin N) A := fun a b => mixed x (a,b) j * ↑u⁻¹
  let k : Matrix (Fin N) (Fin N) A := fun a b => mixed x i (b,a)
  have hg : g * k = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply,← h.trace]
    exact Finset.sum_congr rfl fun b _ => hm (a,b) (c,b)
  have hk : k * g = 1 := by
    ext a c
    rw [Matrix.mul_apply,Matrix.one_apply,← h.trace']
    exact Finset.sum_congr rfl fun b _ => (mul_comm _ _).trans (hm (b,c) (b,a))
  exact ⟨⟨g,k,hg,hk⟩,fun _ _ => rfl,fun _ _ => rfl⟩

theorem IsPoint.lift (d : IsUnit (mixed x i j)) :
    ∃ g : Change N A, raw g = x ∧ entry g true i = 1 := by
  obtain ⟨u,hu⟩ := d
  obtain ⟨g,hg,hk⟩ := h.liftMatrix u hu.symm
  have hv : third x false j j j * (↑u⁻¹ : A)^3 * third x true i i i = 1 := by
    rw [mul_right_comm,mul_comm _ (third x true _ _ _),h.cube,← hu,← mul_pow,
      Units.mul_inv,one_pow]
  let v : Aˣ := ⟨_,_,hv,(mul_comm _ _).trans hv⟩
  let z : Change N A := (g,v)
  have he (a : Entry N) : entry z true a = mixed x a j * ↑u⁻¹ := hg _ _
  have he' (a : Entry N) : entry z false a = mixed x i a := hk _ _
  have hw : weight z true = third x true i i i := rfl
  have hw' : weight z false = third x false j j j * (↑u⁻¹ : A)^3 := rfl
  refine ⟨z,?_,(he i).trans (by rw [← hu,Units.mul_inv])⟩
  apply tuple_ext
  · intro a b
    rw [mixed_raw,he,he',mul_right_comm,h.rankOne i j,← hu,mul_right_comm,Units.mul_inv,one_mul]
  · intro b a c l
    have hc (r : A) : r * mixed x i j ^ 3 * (↑u⁻¹ : A)^3 = r := by
      rw [mul_assoc,← hu,← mul_pow,Units.mul_inv,one_pow,mul_one]
    cases b
    · rw [third_raw,hw',he',he',he']
      exact Eq.trans (by ring) ((congrArg (· * (↑u⁻¹ : A)^3) (h.rightThird i j a c l).symm).trans
        (hc (third x false a c l)))
    · rw [third_raw,hw,he,he,he]
      exact Eq.trans (by ring) ((congrArg (· * (↑u⁻¹ : A)^3) (h.leftThird i j a c l).symm).trans
        (hc (third x true a c l)))

theorem IsPoint.lift_local [IsLocalRing A] (hN : 0 < N) : ∃ g : Change N A, raw g = x := by
  obtain ⟨_,_,d⟩ := h.unit_chart hN
  obtain ⟨g,hg,_⟩ := h.lift d
  exact ⟨g,hg⟩

end NcCubic.Paper.RelativeGroup
