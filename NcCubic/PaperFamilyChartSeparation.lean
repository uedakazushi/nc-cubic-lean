/- Vanishing on the full standard affine cover is equivalent to
divisibility for homogeneous polynomials. -/
module
public import NcCubic.PaperFamilyChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
universe u
variable {N : ℕ} {A : Type u} [CommRing A] (F : Equation N A)

theorem power_dvd_of_test (t p : Form N A)
    (h : ∀ {R : Type u} [CommRing R] (r : Form N A →+* R),
      r F.form = 0 → IsUnit (r t) → r p = 0) :
    ∃ n : ℕ, F.form ∣ t^n * p := by
  let I := Ideal.span {F.form}
  let q := Ideal.Quotient.mk I
  let S := Localization.Away (q t)
  let r := algebraMap (Form N A ⧸ I) S
  have hF : q F.form = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have ht : IsUnit (r (q t)) := IsLocalization.Away.algebraMap_isUnit (q t)
  have hp : r (q p) = 0 := h (r.comp q) (by rw [RingHom.comp_apply,hF,map_zero]) ht
  obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (q t)) S (q p)).mp hp
  obtain ⟨n,hn⟩ := v.property
  change q t ^ n = v.val at hn
  refine ⟨n,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change q (t^n * p) = 0
  rw [map_mul,map_pow,hn]
  exact hv

theorem chart_eq_zero_of_dvd (i : Fin N) {p : Form N A} (hp : F.form ∣ p) :
    F.chart i p = 0 := by
  obtain ⟨q,rfl⟩ := hp
  rw [map_mul,F.chart_form,zero_mul]

theorem dvd_iff_chart (hN : 2 ≤ N) {p : Form N A} {d : ℕ} (hd : p.IsHomogeneous d) :
    F.form ∣ p ↔ ∀ i, F.chart i p = 0 := by
  refine ⟨fun h i => F.chart_eq_zero_of_dvd i h,fun h => ?_⟩
  have hh (i : Fin N) : ∃ n : ℕ, F.form ∣ X i ^ n * p := by
    apply F.power_dvd_of_test
    intro R _ r hr hz
    rw [← readChart_homogeneous r hr i hz.unit hz.unit_spec.symm hd,h,map_zero,mul_zero]
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  obtain ⟨m,hm⟩ := hh i
  obtain ⟨n,hn⟩ := hh j
  exact divisibility_saturation F i j (by simp [i,j]) m n p hm hn

theorem chart_eq_iff (hN : 2 ≤ N) {p q : Form N A} {d : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) :
    F.form ∣ p-q ↔ ∀ i, F.chart i p = F.chart i q := by
  rw [F.dvd_iff_chart hN (hp.sub hq)]
  simp only [map_sub,sub_eq_zero]

end NcCubic.Paper.Family.Equation
