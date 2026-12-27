/- A smooth relative cubic in at least three variables is saturated
with respect to every coordinate separately. The proof uses the
gradient condition on the residue fields, followed by cancellation
over the whole coefficient ring, including its nilpotents. -/
module
public import NcCubic.PaperFamilyChartSeparation
public import NcCubic.Geometry.PrincipalSaturation

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

namespace Saturation

/-- Restriction to a coordinate hyperplane, written in the original
polynomial ring so that no relabelling of the variables is needed. -/
def omitCoord (i : Fin N) : Form N A →+* Form N A :=
  (aeval (fun j => if j = i then 0 else X j)).toRingHom

theorem omit_C (i : Fin N) (c : A) : omitCoord i (C c) = C c :=
  aeval_C _ _

theorem omit_X (i j : Fin N) :
    omitCoord i (X j : Form N A) = if j = i then 0 else X j :=
  aeval_X _ _

theorem omit_self (i : Fin N) : omitCoord i (X i : Form N A) = 0 := by
  rw [omit_X,ite_eq_left rfl]

theorem omit_base (i : Fin N) (f : A →+* B) (p : Form N A) :
    map f (omitCoord i p) = omitCoord i (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [omit_C,map_C,omit_C]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul_X x j hx =>
    rw [map_mul,map_mul,hx,map_mul,map_mul,map_X,omit_X,omit_X]
    split <;> simp

theorem omit_zero (i : Fin N) (p : Form N A) : eval 0 (omitCoord i p) = eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [omit_C]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | mul_X x j hx =>
    rw [map_mul,map_mul,hx,map_mul,omit_X]
    split <;> simp

theorem omit_eq_zero (i : Fin N) (p : Form N A) : omitCoord i p = 0 ↔ X i ∣ p := by
  let J : Ideal (Form N A) := Ideal.span {X i}
  let q := Ideal.Quotient.mk J
  have hq : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : q.comp (omitCoord i) = q := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [RingHom.comp_apply,omit_C]
    · intro j; rw [RingHom.comp_apply,omit_X]
      split
      · subst j; rw [map_zero,hq]
      · rfl
  constructor
  · intro h
    have h' : q p = 0 := by
      calc
        q p = q (omitCoord i p) := DFunLike.congr_fun he.symm p
        _ = 0 := by rw [h,map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h')
  · rintro ⟨w,rfl⟩
    rw [map_mul,omit_self,zero_mul]

theorem two_others (hN : 3 ≤ N) (i : Fin N) :
    ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin N) (by simp; omega) i
  have hl : ({i,j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_pair hj.symm,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨j,k,hj,hk.1,Ne.symm hk.2⟩

/-- If Xᵢ divides the cubic, the restricted cofactor divides powers
of two distinct remaining variables. That would make it a unit,
although it vanishes at the origin. -/
theorem omit_ne {K : Type*} [Field K] (F : Equation N K) (hN : 3 ≤ N) (i : Fin N) :
    omitCoord i F.form ≠ 0 := by
  intro hz
  obtain ⟨Q,hQ⟩ := (omit_eq_zero i _).mp hz
  have hd : (pderiv i F.form).IsHomogeneous 2 := F.homogeneous.pderiv
  have hv : eval 0 (pderiv i F.form) = 0 := by
    rw [eval_zero,constantCoeff_eq]
    exact hd.coeff_eq_zero (by simp)
  have hv' : eval 0 (omitCoord i Q) = 0 := by
    rw [omit_zero]
    rw [hQ,pderiv_mul,pderiv_X_self] at hv
    simpa using hv
  have he : gradientIdeal F.form ≤ (Ideal.span {omitCoord i Q}).comap (omitCoord i) := by
    rw [gradient_le_iff]
    intro j
    rw [Ideal.mem_comap,hQ,pderiv_mul,map_add,map_mul,map_mul,omit_self,
      zero_mul,add_zero,Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hp (j : Fin N) (hj : j ≠ i) : ∃ m : ℕ, omitCoord i Q ∣ X j ^ m := by
    obtain ⟨m,hm⟩ := F.smooth j
    have ht := he hm
    rw [Ideal.mem_comap,map_pow,omit_X,ite_eq_right hj,Ideal.mem_span_singleton] at ht
    exact ⟨m,ht⟩
  obtain ⟨j,k,hj,hk,hjk⟩ := two_others hN i
  obtain ⟨m,hm⟩ := hp j hj
  obtain ⟨n,hn⟩ := hp k hk
  have hu : IsUnit (omitCoord i Q) :=
    Geometry.PrincipalSaturation.relprime_powers
      (Geometry.PrincipalSaturation.relprime_X j k hjk) m n hm hn
  exact (hu.map (eval 0)).ne_zero hv'

end Saturation

open Saturation
variable (F : Equation N A) (hN : 3 ≤ N) (i : Fin N) {k d : ℕ} {p : Form N A}

include hN

theorem omit_mul_injective : Function.Injective (fun q => omitCoord i F.form * q) := by
  apply mul_injective_of_fibres
  intro J hJ
  let := Ideal.Quotient.field J
  rw [omit_base]
  exact omit_ne (F.base (Ideal.Quotient.mk J)) hN i

theorem dvd_of_X_mul (h : F.form ∣ X i * p) : F.form ∣ p := by
  obtain ⟨q,hq⟩ := h
  have e : omitCoord i q = 0 := by
    apply F.omit_mul_injective hN i
    dsimp only
    rw [← map_mul,← hq,map_mul,omit_self,zero_mul,mul_zero]
  obtain ⟨w,rfl⟩ := (omit_eq_zero i q).mp e
  refine ⟨w,(MvPolynomial.isRegular_X (n := i)).left ?_⟩
  exact hq.trans (mul_left_comm _ _ _)

theorem dvd_of_X_pow_mul (h : F.form ∣ X i ^ k * p) : F.form ∣ p := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (F.dvd_of_X_mul hN i h)

theorem dvd_iff_X_pow_mul : F.form ∣ p ↔ F.form ∣ X i ^ k * p :=
  ⟨fun h => dvd_mul_of_dvd_right h _,F.dvd_of_X_pow_mul hN i⟩

/-- A single chart detects vanishing of any homogeneous equation,
even after arbitrary base change. -/
theorem dvd_iff_single_chart (hd : p.IsHomogeneous d) :
    F.form ∣ p ↔ F.chart i p = 0 := by
  refine ⟨F.chart_eq_zero_of_dvd i,fun h => ?_⟩
  have hp : ∃ k : ℕ, F.form ∣ X i ^ k * p := by
    apply F.power_dvd_of_test
    intro R _ r hr hz
    rw [← readChart_homogeneous r hr i hz.unit hz.unit_spec.symm hd,h,map_zero,mul_zero]
  exact F.dvd_of_X_pow_mul hN i hp.choose_spec

theorem eq_iff_single_chart {q : Form N A} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) :
    F.form ∣ p-q ↔ F.chart i p = F.chart i q := by
  rw [F.dvd_iff_single_chart hN i (hp.sub hq),map_sub,sub_eq_zero]

end NcCubic.Paper.Family.Equation
