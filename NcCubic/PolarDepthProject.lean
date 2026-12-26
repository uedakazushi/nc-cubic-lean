/- Projection to the desired degree commutes with every homogeneous
transition operator, including on a nonreduced thickening. -/
module
public import NcCubic.PolarDepthSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Geometry Family
variable {N k h : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} (L : Stage D k)
set_option maxHeartbeats 600000

def offset (D : Atlas F ι) (b : Bool) : ℕ := if b then 0 else D.d

theorem U_degree (b : Bool) (i a : ι) :
    (L.U (!b) i a).IsHomogeneous (L.E + offset D b) := by
  cases b
  · exact (L.hs i).mul (D.hom i a)
  · have he := (L.hu i).mul (D.hom a i)
    rw [Nat.sub_add_cancel L.above] at he
    exact he

structure Representative (b : Bool) (a : ι) (h : ℕ) (p : S N) (w : ι → S N) : Prop where
  degree : ∀ i, (w i).IsHomogeneous (h+(L.E+offset D b))
  initial : ∀ i, red F.form (w i) = red F.form (p * L.U (!b) i a)
  law : ∀ i j, red (F.form ^ k) (L.T b i j * w j) = red (F.form ^ k) (L.s j ^ 2 * w i)

theorem project {p : S N} (hp : p.IsHomogeneous h) (hg : L.Good k p) (b : Bool) (a : ι) :
    ∃ w, L.Representative b a h p w := by
  obtain ⟨w,d,H⟩ := hg b a
  let r := h + (L.E + offset D b)
  refine ⟨fun i => homogeneousComponent r (w i),fun i => hom _ _,?_,?_⟩
  · intro i
    have he := component F.homogeneous (H.initial i) r
    rw [homogeneousComponent_eq_self (hp.mul (L.U_degree b i a))] at he
    exact he
  · intro i j
    have he := component (F.homogeneous.pow k) (H.law i j) (2*L.E+r)
    have hs : (L.s j ^ 2).IsHomogeneous (2*L.E) := by
      rw [mul_comm]
      exact (L.hs j).pow 2
    rw [homogeneousComponent_mul_homogeneous_left _ (L.T_degree b i j),
      homogeneousComponent_mul_homogeneous_left _ hs] at he
    exact he

end NcCubic.Paper.Polar.Formal.Stage
