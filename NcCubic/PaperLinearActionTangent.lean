/- An infinitesimal motion of the projective hypersurface determines a
quadratic alternating tuple on the cone. Its gradient contraction is a
linear syzygy times the cubic, so the tuple is horizontal. -/
module
public import NcCubic.PaperFixedSyzygy
public import NcCubic.PaperFamilyUniqueness
public import NcCubic.PaperFamilyHypersurface
public import NcCubic.PaperFamilySections
public import NcCubic.PaperFamilyDirectional
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction.Tangent
open MvPolynomial Family
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000
variable {A : Type} [CommRing A] {N : ℕ} (F : Equation N A)

theorem linear_zero (L : Fin N → Form N A) (hL : ∀ i, (L i).IsHomogeneous 1)
    (he : ∑ i, L i * pderiv i F.form = 0) : L = 0 := by
  let M := Matrix.of (fun i j => (pderiv j (L i)).coeff 0)
  have hm : linearForm M = L := by
    funext i
    calc
      linearForm M i = ∑ j, X j * pderiv j (L i) := by
        apply Finset.sum_congr rfl
        intro j _
        have hd : (pderiv j (L i)).IsHomogeneous 0 := (hL i).pderiv
        dsimp only [M,Matrix.of_apply]
        rw [mul_comm,← homogeneousComponent_zero,homogeneousComponent_eq_self hd]
      _ = L i := by simpa using (hL i).sum_X_mul_pderiv
  have hz : M = 0 := ProjectiveAut.linear_syzygy F M (by rw [hm]; exact he)
  rw [← hm,hz]
  funext i
  simp [linearForm]

theorem quadratic_zero [Algebra ℂ A] (hN : 5 ≤ N) (q : Pair N A)
    (hs : ∀ i j, q j i = -q i j) (hd : ∀ i j, (q i j).IsHomogeneous 2)
    (ht : ∀ j, F.form ∣ ∑ i, q i j * pderiv i F.form)
    (he : ∀ i j k, F.form ∣ Family.eulerWedge2 q i j k) : q = 0 := by
  choose L hL using ht
  have hl (i : Fin N) : (L i).IsHomogeneous 1 := by
    apply F.degree_of_mul (by omega)
    rw [← hL]
    exact IsHomogeneous.sum _ _ _ (fun j _ => (hd j i).mul F.homogeneous.pderiv)
  have hz : ∑ i, L i * pderiv i F.form = 0 := by
    apply F.mul_injective (by omega)
    dsimp only
    rw [mul_zero,Finset.mul_sum]
    simp only [← mul_assoc,← hL,Finset.sum_mul]
    apply sum_skew
    intro i j
    rw [hs]
    ring
  have hz' := linear_zero F L hl hz
  have hh : Horizontal F.form q := ⟨hs,hd,fun i => by rw [hL,hz',Pi.zero_apply,mul_zero]⟩
  exact hh.zero_of_readout hN he

theorem lift (hN : 3 ≤ N) (d : ℕ) (s : ∀ i, F.Chart i) (hs : F.Glues d s) :
    ∃ p : Form N A, p.IsHomogeneous d ∧ ∀ i, F.chart i p = s i := by
  obtain ⟨m,f,hf,he⟩ := F.chart_numerators s d
  obtain ⟨e,g,hg,hh,he'⟩ := F.common_overlap m d f hf (by simp only [he]; exact hs)
  obtain ⟨p,hp⟩ := glue_numerators F hN e g hh
  refine ⟨homogeneousComponent d p,homogeneousComponent_isHomogeneous _ _,fun i => ?_⟩
  have hd : g i - X i ^ e * p ∈ F.coneIdeal.toIdeal := Ideal.mem_span_singleton.mpr (hp i)
  have ht := homogeneousComponent_mem_of_mem F.coneIdeal.isHomogeneous hd (e+d)
  have hx : (X i ^ e : Form N A).IsHomogeneous e := by simpa using (isHomogeneous_X A i).pow e
  rw [map_sub,homogeneousComponent_eq_self (hg i),
    Geometry.homogeneousComponent_mul_homogeneous_left p hx] at ht
  have hz := F.chart_eq_zero_of_dvd i (Ideal.mem_span_singleton.mp ht)
  rw [map_sub,map_mul,map_pow,F.chart_self,one_pow,one_mul,he',he,sub_eq_zero] at hz
  exact hz.symm

abbrev Entries := ∀ i, Fin N → F.Chart i

def output (D : Entries F) (i a b : Fin N) : F.Chart i :=
  F.chart i (X a) * D i b - F.chart i (X b) * D i a

theorem tangent_output (D : Entries F)
    (ht : ∀ i, ∑ k, D i k * F.chart i (pderiv k F.form) = 0) (i a : Fin N) :
    ∑ k, output F D i k a * F.chart i (pderiv k F.form) = 0 := by
  have he : ∑ k, F.chart i (X k) * F.chart i (pderiv k F.form) = 0 := by
    simp only [← map_mul,← map_sum,F.homogeneous.sum_X_mul_pderiv,map_nsmul,F.chart_form,nsmul_zero]
  calc
    _ = (∑ k, F.chart i (X k) * F.chart i (pderiv k F.form)) * D i a -
        F.chart i (X a) * (∑ k, D i k * F.chart i (pderiv k F.form)) := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by unfold output; ring
    _ = 0 := by rw [he,ht,mul_zero,zero_mul,sub_zero]

theorem zero [Algebra ℂ A] (hN : 5 ≤ N) (D : Entries F)
    (h0 : ∀ i, D i i = 0)
    (ht : ∀ i, ∑ k, D i k * F.chart i (pderiv k F.form) = 0)
    (hg : ∀ a b, F.Glues 2 (fun i => output F D i a b)) : D = 0 := by
  choose S hS hS' using fun a b => lift F (by omega) 2 _ (hg a b)
  obtain ⟨c,hc⟩ := (nat_unit (A := A) 2 (by decide)).exists_left_inv
  have hc' : c * 2 = 1 := by simpa using hc
  let q : Pair N A := fun a b => C c * (S a b - S b a)
  have hs (i j : Fin N) : q j i = - q i j := by dsimp [q]; ring
  have hd (i j : Fin N) : (q i j).IsHomogeneous 2 := ((hS i j).sub (hS j i)).C_mul _
  have he (i a b : Fin N) : F.chart i (q a b) = output F D i a b := by
    have hu : F.chart i (C c) * 2 = 1 :=
      by simpa only [map_mul,map_ofNat,map_one] using congrArg (fun r => F.chart i (C r)) hc'
    dsimp only [q]
    rw [map_mul,map_sub,hS',hS']
    have h : output F D i b a = - output F D i a b := by unfold output; ring
    rw [h,sub_neg_eq_add,← two_mul,← mul_assoc,hu,one_mul]
  have ht' (j : Fin N) : F.form ∣ ∑ i, q i j * pderiv i F.form := by
    have hm : (∑ i, q i j * pderiv i F.form).IsHomogeneous 4 :=
      IsHomogeneous.sum _ _ _ (fun i _ => (hd i j).mul F.homogeneous.pderiv)
    rw [F.dvd_iff_chart (by omega) hm]
    intro a
    simp only [map_sum,map_mul,he]
    exact tangent_output F D ht a j
  have hw (a b c : Fin N) : F.form ∣ Family.eulerWedge2 q a b c := by
    have hm : (Family.eulerWedge2 q a b c).IsHomogeneous 3 :=
      (((isHomogeneous_X A a).mul (hd b c)).sub
        ((isHomogeneous_X A b).mul (hd a c))).add ((isHomogeneous_X A c).mul (hd a b))
    rw [F.dvd_iff_chart (by omega) hm]
    intro i
    simp only [Family.eulerWedge2,map_sub,map_add,map_mul,he,output]
    ring
  have hz := quadratic_zero F hN q hs hd ht' hw
  funext i j
  have hh := he i i j
  rw [hz,Pi.zero_apply,Pi.zero_apply,map_zero,output,F.chart_self,h0,one_mul,mul_zero,sub_zero] at hh
  exact hh.symm

open Equation
/-- The quotient rule for changing charts, cleared of denominators. -/
def Overlap (D : Entries F) : Prop :=
  ∀ {R : Type} [CommRing R] (r : Form N A →+* R) (hr : r F.form = 0)
    (i j a : Fin N) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w),
    (z : R)^2 * readChart r hr i z hz (output F D i j a) =
      (w : R)^2 * readChart r hr j w hw (D j a)

theorem glues (D : Entries F) (h : Overlap F D) (a b : Fin N) :
    F.Glues 2 (fun i => output F D i a b) := by
  intro R _ r hr i j z w hz hw
  let e := readChart r hr i z hz
  let f := readChart r hr j w hw
  have he (l : Fin N) : ↑z * e (F.chart i (X l)) = r (X l) := readChart_X r hr i z hz l
  have hf (l : Fin N) : ↑w * f (F.chart j (X l)) = r (X l) := readChart_X r hr j w hw l
  have ho (l : Fin N) : (z : R)^2 * e (output F D i j l) = (w : R)^2 * f (D j l) :=
    h r hr i j l z w hz hw
  have h1 : ↑w * e (output F D i a b) =
      r (X a) * e (output F D i j b) - r (X b) * e (output F D i j a) := by
    rw [← hw,← he,← he,← he]
    simp only [output,map_sub,map_mul]
    ring
  have h2 : ↑w * f (output F D j a b) = r (X a) * f (D j b) - r (X b) * f (D j a) := by
    rw [← hf,← hf]
    simp only [output,map_sub,map_mul]
    ring
  apply w.isUnit.mul_left_cancel
  change ↑w * ((z : R)^2 * e _) = ↑w * ((w : R)^2 * f _)
  rw [mul_left_comm,mul_left_comm (w : R),h1,h2]
  simp only [mul_sub,mul_left_comm ((z : R)^2) (r _),ho,mul_left_comm ((w : R)^2) (r _)]

/-- Every compatible family of vector fields on the standard charts is
zero, over an arbitrary complex test algebra. -/
theorem vanishing [Algebra ℂ A] (hN : 5 ≤ N) (D : ∀ i, F.Chart i → F.Chart i)
    (hc : ∀ i a, D i (F.chart i (C a)) = 0)
    (ha : ∀ i p q, D i (p + q) = D i p + D i q)
    (hm : ∀ i p q, D i (p*q) = p * D i q + q * D i p)
    (ho : Overlap F (fun i j => D i (F.chart i (X j)))) : D = 0 := by
  let E : Entries F := fun i j => D i (F.chart i (X j))
  have he (i : Fin N) (p : Form N A) : D i (F.chart i p) = direction (F.chart i) (E i) p :=
    direction_formula _ (fun p => D i (F.chart i p)) (hc i)
      (fun p q => by rw [map_add,ha]) (fun p q => by rw [map_mul,hm]) p
  have hz (i : Fin N) : D i 0 = 0 := by simpa using hc i 0
  have hself (i : Fin N) : E i i = 0 := by
    simp only [E,F.chart_self]
    simpa using hc i 1
  have ht (i : Fin N) : direction (F.chart i) (E i) F.form = 0 := by
    rw [← he,F.chart_form,hz]
  have hE := zero F hN E hself ht (glues F E ho)
  funext i x
  obtain ⟨p,rfl⟩ := F.chart_surjective i x
  simp [he,hE,direction]

end NcCubic.Paper.LinearAction.Tangent
