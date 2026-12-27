/- The induced arrow of cubic schemes depends only on the projective
matrix. It commutes with arbitrary base change, without any reducedness
or flatness assumption. -/
module
public import NcCubic.PaperRelativePGLChange

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.LinearChange
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open SchemeAut (over projection transport coefficient_mk)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
    (F G : Equation (n+1) A) (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

theorem map_scalar (h : Change.cubic g F.form = F.form)
    (he : Matrix.ProjGenLinGroup.mk g.1 = 1) : map F F g h = 𝟙 _ := by
  have ho : Matrix.ProjGenLinGroup.mk (1 : GLN (n+1) A) ∈ ProjectiveAut.group F := by
    rw [_root_.map_one]
    exact (ProjectiveAut.group F).one_mem
  have hm : Matrix.ProjGenLinGroup.mk g.1 ∈ ProjectiveAut.group F := by
    rw [he]
    exact (ProjectiveAut.group F).one_mem
  rw [map_fixed F g h hm,SchemeAut.morphism_eq F hm ho (he.trans (_root_.map_one _).symm),
    SchemeAut.morphism_one]

theorem map_eq (k : Change (n+1) A) (hk : Change.cubic k F.form = G.form)
    (e : Matrix.ProjGenLinGroup.mk g.1 = Matrix.ProjGenLinGroup.mk k.1) :
    map F G g hg = map F G k hk := by
  have h : Change.cubic (k*g⁻¹) G.form = G.form := by
    rw [Change.cubic_mul,inverse F G g hg,hk]
  have he : Matrix.ProjGenLinGroup.mk (k*g⁻¹).1 = 1 := by
    rw [Prod.fst_mul,Prod.fst_inv,_root_.map_mul,map_inv,e,mul_inv_cancel]
  have hc : Change.cubic (k*g⁻¹*g) F.form = G.form := by rw [inv_mul_cancel_right,hk]
  rw [← Category.comp_id (map F G g hg),← map_scalar G _ h he,← map_mul F G G g hg _ h hc]
  revert hc
  rw [inv_mul_cancel_right]
  exact fun _ => rfl

include hg in
theorem base (e : A →+* B) :
    Change.cubic (Change.base e g) (F.base e).form = (G.base e).form := by
  rw [Equation.base,Equation.base,Change.cubic_base,hg]

theorem natural (e : A →+* B) :
    map (F.base e) (G.base e) (Change.base e g) (base F G g hg e) ≫
      transport G (G.base e) e rfl = transport F (F.base e) e rfl ≫ map F G g hg := by
  rw [map,map,transport,transport,← Proj.map_comp,← Proj.map_comp]
  apply Proj.map_congr
  apply GradedRingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply,GradedRingHom.comp_apply,pull_mk,coefficient_mk,
    coefficient_mk,pull_mk,← transform_base,map_inv]
  rfl

end NcCubic.Paper.RelativePGL.LinearChange
