/- Evaluation on the line from x to the universal point detects
regular elements modulo homogeneous forms invariant under translation
in the direction x. -/
module
public import NcCubic.PolarDepthInterface
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N : ℕ}

def line (x : Vec N) : S N →+* Polynomial (S N) :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.C (C (x i)) + Polynomial.X * Polynomial.C (X i - C (x i))

def Along (x : Vec N) (p : S N) : Prop :=
  ∃ d : ℕ, line x p = Polynomial.X^d * Polynomial.C p


theorem eval_line (x y : Vec N) (c : ℂ) (p : S N) :
    eval y (Polynomial.eval (C c) (line x p)) = eval (x + c • (y-x)) p := by
  have he : (eval y).comp ((Polynomial.evalRingHom (C c)).comp (line x)) =
      eval (x + c • (y-x)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,line,eval₂Hom_C,Polynomial.coe_evalRingHom,
        Polynomial.eval_C,eval_C]
    · intro i
      simp only [RingHom.comp_apply,line,eval₂Hom_X',Polynomial.coe_evalRingHom,
        Polynomial.eval_C,Polynomial.eval_X,
        eval_C,map_add,map_mul,map_sub,eval_X,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact DFunLike.congr_fun he p

theorem line_zero (x : Vec N) (p : S N) :
    Polynomial.eval 0 (line x p) = C (eval x p) := by
  apply MvPolynomial.funext
  intro y
  simpa only [map_zero,zero_smul,add_zero,eval_C] using eval_line x y 0 p

theorem line_one (x : Vec N) (p : S N) :
    Polynomial.eval 1 (line x p) = p := by
  apply MvPolynomial.funext
  intro y
  simpa only [map_one,one_smul,add_sub_cancel] using eval_line x y 1 p

variable {T : Type} [CommRing T] (q : S N →+* T) {x : Vec N} {f p : S N}

def imageLine (x : Vec N) := (Polynomial.mapRingHom q).comp (line x)

theorem Along.vanish (h : Along x p) (hp : q p = 0) : imageLine q x p = 0 := by
  obtain ⟨d,hd⟩ := h
  simp [imageLine,hd,hp]

theorem line_regular (hf : eval x f ≠ 0) (h : imageLine q x (f*p) = 0) : q p = 0 := by
  have hu : IsUnit ((imageLine q x f : Polynomial T) : PowerSeries T) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
    change IsUnit (Polynomial.eval 0 (Polynomial.map q (line x f)))
    rw [Polynomial.eval_map,← map_zero q,Polynomial.eval₂_at_apply,line_zero]
    exact ((isUnit_iff_ne_zero.mpr hf).map C).map q
  have hz : imageLine q x p = 0 := by
    rw [map_mul] at h
    apply Polynomial.coe_eq_zero_iff.mp
    apply hu.mul_left_cancel
    rw [mul_zero,← Polynomial.coe_mul,h,Polynomial.coe_zero]
  have he := congrArg (Polynomial.eval (q 1)) hz
  change Polynomial.eval (q 1) (Polynomial.map q (line x p)) = Polynomial.eval _ 0 at he
  rwa [Polynomial.eval_map,Polynomial.eval₂_at_apply,line_one,Polynomial.eval_zero] at he

end NcCubic.Paper.Polar.Formal
