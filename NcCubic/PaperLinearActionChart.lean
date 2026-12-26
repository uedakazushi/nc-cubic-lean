/- Degree-zero fractions on a homogeneous principal open, evaluated at
an actual complex point. The associated prime in the affine chart maps
to the homogeneous core of the evaluation kernel. -/
module
public import NcCubic.PaperLinearActionPoints
public import StacksFrontier.AlgebraicGeometry.ProjShared.RelevantCover

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}

def prime {B : Type} [CommRing B] (w : B →+* ℂ) : PrimeSpectrum B :=
  ⟨RingHom.ker w,RingHom.ker_isPrime w⟩

def chartEval (r : A →+* ℂ) (hr : r f ≠ 0) : Away 𝒜 f →+* ℂ :=
  (IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hr)).comp
    (algebraMap (Away 𝒜 f) (Localization.Away f))

theorem chartEval_constant (r : A →+* ℂ) (hr : r f ≠ 0) (c : 𝒜 0) :
    chartEval 𝒜 r hr (fromZeroRingHom 𝒜 _ c) = r c :=
  IsLocalization.Away.lift_eq (S := Localization.Away f) f (isUnit_iff_ne_zero.mpr hr) c

theorem chartEval_mul (r : A →+* ℂ) (hr : r f ≠ 0) (z : Away 𝒜 f) (a : A) (b : A)
    (h : algebraMap A (Localization.Away f) a = b • z.val) :
    r a = r b * chartEval 𝒜 r hr z := by
  let l : Localization.Away f →+* ℂ := IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hr)
  have hl (c : A) : l (algebraMap A (Localization.Away f) c) = r c :=
    IsLocalization.Away.lift_eq _ _ _
  rw [← hl a,h,Algebra.smul_def,map_mul,hl]
  rfl

theorem chartEval_mk (r : A →+* ℂ) (hr : r f ≠ 0) (hf : f ∈ 𝒜 m)
    (d : ℕ) (a : A) (ha : a ∈ 𝒜 (d • m)) :
    r a = r f ^ d * chartEval 𝒜 r hr (Away.mk 𝒜 hf d a ha) := by
  rw [← map_pow]
  apply chartEval_mul
  rw [Algebra.smul_def,mul_comm,Away.val_mk,Localization.mk_eq_mk']
  exact (IsLocalization.mk'_spec _ _ _).symm

theorem mem_chart (hf : f ∈ 𝒜 m) (hm : 0 < m) (w : Away 𝒜 f →+* ℂ)
    {d : ℕ} {g : A} (hg : g ∈ 𝒜 d) (hd : 0 < d) :
    g ∈ (Proj.awayι 𝒜 f hf hm (prime w)).asHomogeneousIdeal ↔
      w (Away.isLocalizationElem hf hg) = 0 := by
  apply not_iff_not.mp
  change prime w ∈ Proj.awayι 𝒜 f hf hm ⁻¹ᵁ Proj.basicOpen 𝒜 g ↔ _
  rw [Proj.awayι_preimage_basicOpen 𝒜 hf hm hg hd]
  rfl

theorem awayι_chartEval (r : A →+* ℂ) (hr : r f ≠ 0)
    (h1 : ∃ a ∈ 𝒜 1, r a ≠ 0) (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Proj.awayι 𝒜 f hf hm (prime (chartEval 𝒜 r hr)) = project 𝒜 r h1 := by
  let x := Proj.awayι 𝒜 f hf hm (prime (chartEval 𝒜 r hr))
  have hfx : f ∉ x.asHomogeneousIdeal := by
    change x ∈ Proj.basicOpen 𝒜 f
    rw [← Proj.opensRange_awayι 𝒜 f hf hm]
    exact Set.mem_range_self _
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d g hg
  rw [mem_project 𝒜 r h1 hg]
  have hx : g ∈ x.asHomogeneousIdeal ↔ f * g ∈ x.asHomogeneousIdeal :=
    ⟨x.asHomogeneousIdeal.toIdeal.mul_mem_left f,fun h => (x.isPrime.mem_or_mem h).resolve_left hfx⟩
  rw [hx,mem_chart 𝒜 hf hm _ (SetLike.mul_mem_graded hf hg) (by omega)]
  have he := chartEval_mk 𝒜 r hr hf (m+d) ((f*g)^m)
    (by convert SetLike.pow_mem_graded m (SetLike.mul_mem_graded hf hg) using 2; exact mul_comm _ _)
  rw [map_pow,map_mul] at he
  rw [← mul_eq_zero_iff_left (pow_ne_zero (m+d) hr)]
  change _ * chartEval 𝒜 r hr (Away.mk 𝒜 hf (m+d) ((f*g)^m) _) = 0 ↔ _
  rw [← he,pow_eq_zero_iff (by omega : m ≠ 0),mul_eq_zero_iff_left hr]

end NcCubic.Paper.LinearAction
