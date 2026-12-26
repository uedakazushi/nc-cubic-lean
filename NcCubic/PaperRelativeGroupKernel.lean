/- The kernel of the matrix coordinate map over every algebra is
exactly the central copy of the multiplicative group. -/
module
public import NcCubic.PaperRelativeGroupProducts

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family
variable {N : ℕ} {A : Type} [CommRing A]

theorem raw_one_iff (hN : 0 < N) (g : Change N A) :
    raw g = raw 1 ↔ ∃ u : Aˣ, Change.center N u = g := by
  constructor
  · intro hg
    let a : Entry N := (⟨0,hN⟩,⟨0,hN⟩)
    have hm (i : Entry N) :
        entry g true i * entry g false a = if i.1 = i.2 then 1 else 0 := by
      rw [← mixed_raw,hg,mixed_raw]
      simp [entry,direct,a,Matrix.one_apply]
    have hu : entry g true a * entry g false a = 1 := by simp [hm,a]
    let u : Aˣ := ⟨_,_,hu,(mul_comm _ _).trans hu⟩
    refine ⟨u,Prod.ext ?_ ?_⟩
    · apply Units.ext
      ext i j
      change (scalar N u).val i j = entry g true (i,j)
      rw [scalar_entry]
      apply (u⁻¹).isUnit.mul_right_cancel
      rw [show (↑u⁻¹ : A) = entry g false a from rfl,hm]
      split <;> simp [show (u : A) = entry g true a from rfl,hu]
    · have ht : third (raw g) true a a a = 1 := by
        rw [hg,third_raw]
        simp [weight,entry,direct,a]
      change ↑g.2⁻¹ * (u : A) * (u : A) * (u : A) = 1 at ht
      apply Units.ext
      change ↑(u^3) = (g.2 : A)
      apply g.2⁻¹.isUnit.mul_left_cancel
      rw [Units.inv_mul,Units.val_pow_eq_pow_val,pow_succ,pow_two,← mul_assoc,← mul_assoc]
      exact ht
  · rintro ⟨u,rfl⟩
    exact raw_center u

theorem raw_eq_iff (hN : 0 < N) (g h : Change N A) :
    raw g = raw h ↔ ∃ u : Aˣ, g * Change.center N u = h := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (raw_one_iff hN (g⁻¹*h)).mp
      (by rw [raw_mul,← he,← raw_mul,inv_mul_cancel])
    exact ⟨u,by rw [hu,mul_inv_cancel_left]⟩
  · rintro ⟨u,rfl⟩
    exact (raw_mul_center _ _).symm

end NcCubic.Paper.RelativeGroup
