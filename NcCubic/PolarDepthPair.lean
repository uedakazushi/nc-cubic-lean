/- Pairing a section with a dual section yields a global polynomial
of degree twice the multiplier degree plus the original degree. -/
module
public import NcCubic.PolarDepthProject
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Geometry Family
variable {N k h : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} {L : Stage D k}
variable {a b : ι} {p q : S N} {v w : ι → S N}
set_option maxHeartbeats 650000

def Paired (L : Stage D k) (v w : ι → S N) (z : S N) : Prop :=
  ∀ i, red (F.form^k) (v i * w i) = red (F.form^k) (L.s i ^ 2 * z)

namespace Representative

variable (V : L.Representative true a h p v) (W : L.Representative false b h q w)
include V W

theorem product_degree (i : ι) :
    (v i * w i).IsHomogeneous (2*L.E+(2*h+D.d)) := by
  have he := (V.degree i).mul (W.degree i)
  simp only [offset,Bool.false_eq_true,ite_false,ite_true] at he
  rwa [show 2*L.E+(2*h+D.d) = h+(L.E+0)+(h+(L.E+D.d)) by omega]

theorem scalar_law (i j : ι) :
    red (F.form^k) (L.s i^2) • red (F.form^k) (v j * w j) =
      red (F.form^k) (L.s j^2) • red (F.form^k) (v i * w i) := by
  have hv : red (F.form^k) (L.g i j * v i) = red (F.form^k) (L.s i ^ 2 * v j) := V.law j i
  have hw : red (F.form^k) (L.g i j * w j) = red (F.form^k) (L.s j ^ 2 * w i) := W.law i j
  simp only [map_mul,smul_eq_mul] at hv hw ⊢
  linear_combination red (F.form^k) (v i) * hw - red (F.form^k) (w j) * hv

theorem paired (hk : 0 < k) :
    ∃ z : S N, z.IsHomogeneous (2*h+D.d) ∧ L.Paired v w z := by
  have hd : 2 ≤ Module.depth (R (F.form^k)) (point (F.form^k)) (R (F.form^k)) :=
    (show (2 : ℕ∞) ≤ 4 by decide).trans (D.depth_power hk)
  obtain ⟨y,hy⟩ := Koszul.zero (L.cover.layers k 2) hd
    (fun i => red (F.form^k) (v i * w i)) (V.scalar_law W)
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨_,hom u _,?_⟩
  intro i
  have he : red (F.form^k) (v i * w i) = red (F.form^k) (L.s i ^ 2 * u) := by
    rw [map_mul _ (L.s i ^ 2)]
    exact hy i
  have hc := component (F.homogeneous.pow k) he (2*L.E+(2*h+D.d))
  have hi : (L.s i ^ 2).IsHomogeneous (2*L.E) := by rw [mul_comm]; exact (L.hs i).pow _
  rw [homogeneousComponent_eq_self (V.product_degree W i),
    homogeneousComponent_mul_homogeneous_left _ hi] at hc
  exact hc

end Representative
end NcCubic.Paper.Polar.Formal.Stage
