/- The order exceeds the degree of every minor, so all minors
vanish as actual polynomials in the regular ambient ring. -/
module
public import NcCubic.PolarDepthProducts

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k h : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} (L : Stage D k)

theorem ranked (p : Bool → S N)
    (hp : ∀ i, (p i).IsHomogeneous h ∧ L.Good k (p i))
    (hd : 2*h+D.d+(2*h+D.d) < 3*k) :
    ∃ B : Bool × ι → Bool × ι → S N, RankOne B ∧
      ∀ i j a b, red F.form (B (i,a) (j,b)) =
        red F.form (p i) * red F.form (p j) * red F.form (D.A a b) := by
  have hk : 0 < k := by omega
  choose v hv using fun i a => L.project (hp i).1 (hp i).2 true a
  choose w hw using fun i a => L.project (hp i).1 (hp i).2 false a
  choose B hB he using fun (x y : Bool × ι) =>
    (hv x.1 x.2).paired (hw y.1 y.2) hk
  refine ⟨B,?_,fun i j a b => (he (i,a) (j,b)).initial (hv i a) (hw j b) hk⟩
  intro x y z t
  apply sub_eq_zero.mp
  exact exact_of_short (F.homogeneous.pow k)
    (((hB x y).mul (hB z t)).sub ((hB x t).mul (hB z y))) hd
    ((he x y).minor (he z t) (he x t) (he z y) hk)

end NcCubic.Paper.Polar.Formal.Stage
