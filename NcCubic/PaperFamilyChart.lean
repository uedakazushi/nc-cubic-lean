/- Standard affine opens of the relative hypersurface, with the
coordinate indexed by i set equal to one. Tests of equality on overlaps
use all commutative rings, including the overlap algebra itself. -/
module
public import NcCubic.PaperFamilyCech
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
universe u
variable {N : ℕ} {A : Type u} [CommRing A] {B : Type*} [CommRing B]

def dilate (r : Form N A →+* B) (t : B) : Form N A →+* B :=
  eval₂Hom (r.comp C) (fun j => t * r (X j))

theorem dilate_homogeneous (r : Form N A →+* B) (t : B)
    {p : Form N A} {d : ℕ} (hp : p.IsHomogeneous d) : dilate r t p = t^d * r p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq => rw [map_add, ip, iq, map_add, mul_add]
  | monomial s a ha =>
    have hd : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact ha
    have he : eval₂Hom (r.comp C) (fun j => r (X j)) = r := by
      ext <;> simp
    have hh := congrArg (fun h : Form N A →+* B => h (monomial s a)) he
    rw [← hh]
    simp only [dilate,eval₂Hom_monomial,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,hd]
    ring

namespace Equation
variable (F : Equation N A)

def chartIdeal (i : Fin N) : Ideal (Form N A) := Ideal.span {F.form,X i - 1}

abbrev Chart (i : Fin N) := Form N A ⧸ F.chartIdeal i

def chart (i : Fin N) : Form N A →+* F.Chart i := Ideal.Quotient.mk (F.chartIdeal i)

theorem chart_surjective (i : Fin N) : Function.Surjective (F.chart i) :=
  Ideal.Quotient.mk_surjective

theorem chart_form (i : Fin N) : F.chart i F.form = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem chart_self (i : Fin N) : F.chart i (X i) = 1 := by
  have hh : F.chart i (X i - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub,map_one] at hh
  exact sub_eq_zero.mp hh

variable {F}

theorem chartIdeal_le_ker {i : Fin N} (r : Form N A →+* B) (hr : r F.form = 0)
    (hi : r (X i) = 1) : F.chartIdeal i ≤ RingHom.ker r := by
  apply Ideal.span_le.mpr
  rintro x (rfl | hx)
  · exact RingHom.mem_ker.mpr hr
  · rw [Set.mem_singleton_iff] at hx
    exact RingHom.mem_ker.mpr (by rw [hx,map_sub,hi,map_one,sub_self])

def readChart (r : Form N A →+* B) (hr : r F.form = 0)
    (i : Fin N) (z : Bˣ) (hz : r (X i) = z) : F.Chart i →+* B :=
  Ideal.Quotient.lift (F.chartIdeal i) (dilate r (z⁻¹ : Bˣ)) (fun _ hx =>
    RingHom.mem_ker.mp (chartIdeal_le_ker _
      (by rw [dilate_homogeneous _ _ F.homogeneous,hr,mul_zero])
      (by rw [dilate,eval₂Hom_X',hz,Units.inv_mul]) hx))

theorem readChart_chart (r : Form N A →+* B) (hr : r F.form = 0)
    (i : Fin N) (z : Bˣ) (hz : r (X i) = z) (p : Form N A) :
    readChart r hr i z hz (F.chart i p) = dilate r (z⁻¹ : Bˣ) p := rfl

theorem readChart_homogeneous (r : Form N A →+* B) (hr : r F.form = 0)
    (i : Fin N) (z : Bˣ) (hz : r (X i) = z) {p : Form N A} {d : ℕ} (hp : p.IsHomogeneous d) :
    (z : B)^d * readChart r hr i z hz (F.chart i p) = r p := by
  rw [readChart_chart,dilate_homogeneous _ _ hp,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]

theorem readChart_X (r : Form N A →+* B) (hr : r F.form = 0)
    (i : Fin N) (z : Bˣ) (hz : r (X i) = z) (j : Fin N) :
    (z : B) * readChart r hr i z hz (F.chart i (X j)) = r (X j) := by
  simpa only [pow_one] using readChart_homogeneous r hr i z hz (isHomogeneous_X A j)

variable (F)

/-- Transition law for sections of O_X(d) on the standard affine cover. -/
def Glues (d : ℕ) (s : ∀ i, F.Chart i) : Prop :=
  ∀ {R : Type u} [CommRing R] (r : Form N A →+* R) (hr : r F.form = 0)
    (i j : Fin N) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w),
    (z : R)^d * readChart r hr i z hz (s i) = (w : R)^d * readChart r hr j w hw (s j)

theorem glues_section {p : Form N A} {d : ℕ} (hp : p.IsHomogeneous d) :
    F.Glues d (fun i => F.chart i p) := by
  intro R _ r hr i j z w hz hw
  rw [readChart_homogeneous _ _ _ _ _ hp,readChart_homogeneous _ _ _ _ _ hp]

end Equation
end NcCubic.Paper.Family
