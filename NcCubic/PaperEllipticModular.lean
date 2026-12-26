/- Divergence at the zero scheme, in the tangent frame of the smooth
fourfold. The logarithmic differential of the density is arbitrary. -/
module

public import NcCubic.PaperEllipticPartial

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial
open Join (slot)
open Degeneracy (fiberTangent)
attribute [local instance] MvPolynomial.gradedAlgebra

variable (g : Forms) {R : Type} [Field R] (φ : S →+* R) (s t : Fin 2) (a w b : Fin 3)

/-- Coefficients on the chart normalized at u. These are precisely the
ratios in Degeneracy.ratio_bracket. -/
def ratio (u i j : Coord) : S :=
  X u * bracket g i j - X i * bracket g u j + X j * bracket g u i

theorem ratio_self (u i : Coord) : ratio g u i i = 0 := by
  rw [ratio,bracket_self,mul_zero,zero_sub,neg_add_cancel]

theorem ratio_mixed (h : s ≠ t) (i : Fin 3) :
    ratio g (slot s a) (slot t i) (slot s w) =
      -(X (slot t i) * bracket g (slot s a) (slot s w)) := by
  rw [ratio,bracket_cross _ h.symm,bracket_cross _ h,mul_zero,mul_zero,add_zero,zero_sub]

theorem derivAt_mul (i j : Coord) (p q : S) :
    derivAt g φ i j (p*q) = derivAt g φ i j p * φ q + φ p * derivAt g φ i j q := by
  simp only [derivAt,pderiv_mul,map_add,map_mul]
  ring

theorem derivAt_neg (i j : Coord) (p : S) :
    derivAt g φ i j (-p) = -derivAt g φ i j p := by
  simp only [derivAt,map_neg]
  ring

/-- In the four retained coordinates, the components of the modular
field for the volume with logarithmic density derivative dlog are
∑ᵢ(∂ᵢ πⁱʲ + (∂ᵢ log ρ) πⁱʲ). -/
def modular (dlog : Labels → R) (j : Labels) :=
  ∑ i, let p := ratio g (slot s a) (retained s t w i) (retained s t w j)
       derivAt g φ (slot s b) (retained s t w i) p + dlog i * φ p

variable {g φ s t a w b}

namespace Frame

variable (hf : Frame g φ s t a w b)
include hf

theorem mixed (i : Fin 3) (d : R) :
    let p := ratio g (slot s a) (slot t i) (slot s w)
    derivAt g φ (slot s b) (slot t i) p + d * φ p =
      -φ (bracket g (slot s a) (slot s w)) := by
  have hi : slot t i ≠ (slot s b : Coord) := by simp [slot,hf.different.symm]
  dsimp only
  rw [ratio_mixed _ _ _ _ _ hf.different,derivAt_neg,derivAt_mul,derivAt_X _ _ _ _ _ hi,
    map_neg,map_mul,hf.off]
  simp

theorem modular_w (dlog : Labels → R) :
    modular g φ s t a w b dlog (.inl ()) = -3 * φ (bracket g (slot s a) (slot s w)) := by
  rw [modular,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, retained, Sum.elim_inl, Sum.elim_inr,ratio_self]
  have hd : derivAt g φ (slot s b) (slot s w) 0 = 0 := by simp [derivAt]
  rw [hd,map_zero,mul_zero,add_zero,zero_add]
  simp_rw [hf.mixed]
  simp

theorem modular_ne (dlog : Labels → R) : modular g φ s t a w b dlog ≠ 0 := by
  intro h
  have he := congrFun h (.inl ())
  rw [hf.modular_w, Pi.zero_apply] at he
  have h3 : IsUnit (3 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (3 : ℂ) ≠ 0 by norm_num)).map (φ.comp C)
  exact mul_ne_zero (neg_ne_zero.mpr h3.ne_zero) hf.unit he

end Frame

variable (hg : ResidualZero.FixedSmooth g)

/-- At every point on the curve over any residue field, in every
normalized chart containing it, there is a system of four tangent
coordinates in which the modular field is nonzero for every volume. -/
def Nonvanishing (s : Fin 2) : Prop :=
  ∀ {R : Type} [Field R] (φ : S →+* R) (u : Coord), φ (X u) = 1 →
    (axis hg s).toIdeal ≤ RingHom.ker φ →
    ∃ t a w b, u = slot s a ∧ Frame g φ s t a w b ∧
      (∀ i, vector g φ (slot s b) (retained s t w i) ∈ fiberTangent φ u (equation g)) ∧
      (∀ i j, vector g φ (slot s b) (retained s t w i) (retained s t w j) =
        if j = i then 1 else 0) ∧
      (∀ v ∈ fiberTangent φ u (equation g), (∀ i, v (retained s t w i) = 0) → v = 0) ∧
      ∀ dlog, modular g φ s t a w b dlog (.inl ()) =
        -3 * φ (bracket g (slot s a) (slot s w)) ∧ modular g φ s t a w b dlog ≠ 0

theorem nonvanishing (s : Fin 2) : Nonvanishing hg s := by
  intro R _ φ u hu he
  obtain ⟨t,a,w,b,rfl,hf⟩ := frame hg φ s u hu he
  exact ⟨t,a,w,b,rfl,hf,hf.tangent,hf.dual,hf.determines,
    fun d => ⟨hf.modular_w d,hf.modular_ne d⟩⟩

end NcCubic.Paper.Split
