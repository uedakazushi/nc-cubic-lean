/- Correcting the transition functions by a scalar 1-cochain. -/
module
public import NcCubic.PolarDepthDefect
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Geometry Family
variable {N k : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} {L : Stage D k}
set_option maxHeartbeats 650000

structure Correction (B : L.Defect) where
  c : ι → ι → S N
  homogeneous : ∀ i j, (c i j).IsHomogeneous (4*L.E-3*k)
  formula : ∀ i j l, red F.form (B.error i j l) =
    red F.form (L.s i ^ 2 * c j l - L.s j ^ 2 * c i l + L.s l ^ 2 * c i j)

theorem Defect.has_correction (B : L.Defect) (hk : 0 < k) : Nonempty (Correction B) := by
  obtain ⟨v,hv⟩ := Koszul.two (L.cover.power 2) D.depth_base
    (fun i j l => red F.form (B.error i j l)) (B.cocycle hk)
  choose u hu using fun i j => Ideal.Quotient.mk_surjective (v i j)
  have he (i j l : ι) : red F.form (B.error i j l) =
      red F.form (L.s i ^ 2 * u j l - L.s j ^ 2 * u i l + L.s l ^ 2 * u i j) := by
    rw [hv]
    simp only [red,map_add,map_sub,map_mul,hu,smul_eq_mul]
  refine ⟨⟨_,fun i j => hom (u i j) (4*L.E-3*k),?_⟩⟩
  intro i j l
  have hh (i : ι) : (L.s i ^ 2).IsHomogeneous (2*L.E) := by
    rw [mul_comm]
    exact (L.hs i).pow _
  have h := component F.homogeneous (he i j l) (2*L.E+(4*L.E-3*k))
  rw [homogeneousComponent_eq_self (B.error_degree i j l),map_add,map_sub,
    homogeneousComponent_mul_homogeneous_left _ (hh i),
    homogeneousComponent_mul_homogeneous_left _ (hh j),
    homogeneousComponent_mul_homogeneous_left _ (hh l)] at h
  exact h

theorem expand_equation {f : S N} {x y z g h a b r u v w : S N}
    (hk : 0 < k) (he : g*h-y*a=f^k*b)
    (hg : red f (g*h) = red f (y*a)) (hr : red f (r*a) = red f (x*z))
    (hc : red f (b*r) = red f (x*v-y*w+z*u)) :
    red (f^(k+1)) (((x*y-f^k*u)*g)*((y*z-f^k*v)*h)) =
      red (f^(k+1)) (y^3*((x*z-f^k*w)*a)) := by
  refine next (u := x*y^2*z*b-(x*y*v+u*y*z-f^k*u*v)*(g*h)+y^3*w*a) ?_ ?_
  · linear_combination x*y^2*z * he
  · rw [map_add,map_sub,map_mul (red f) (_+_-_) (g*h),hg]
    simp only [map_add,map_sub,map_mul,map_pow,red_self,zero_pow hk.ne',zero_mul] at hr hc ⊢
    linear_combination
      -red f y^2 * red f b * hr + red f y^2 * red f a * hc

end NcCubic.Paper.Polar.Formal.Stage
