/- Linear syzygies of the universal gradient vanish over arbitrary
bases, by exactness of the same finite matrix on every closed fibre. -/
module
public import NcCubic.PaperFamilySyzygy
public import NcCubic.PaperFamilyVariables

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {K A : Type*} [Field K] [CommRing A]

theorem field_syzygy (F : Equation N K) (M : Matrix (Fin N) (Fin N) K)
    (h : ∑ i, linearForm M i * pderiv i F.form = 0) : M = 0 := by
  let g := fun i => pderiv i F.form
  have hg : ∀ i, (g i).IsHomogeneous 2 := fun i => F.homogeneous.pderiv
  have hm := (Koszul.isH1Regular_iff_forall g).mp F.gradient_regular (linearForm M) h
  have he := GradientSyzygy.eq_zero_of_mem_relation_span_of_totalDegree_lt g hg hm
    (fun i => Nat.lt_succ_of_le (linearForm_degree M i).totalDegree_le)
  ext i j
  have hx := congrArg (pderiv j) (congrFun he i)
  rw [linearForm_deriv,Pi.zero_apply,map_zero] at hx
  simpa using congrArg constantCoeff hx

def columns (p : Form N A) (t : Fin N × Fin N) := X t.2 * pderiv t.1 p

theorem columns_apply (p : Form N A) (x : Fin N × Fin N → A) :
    (∑ t, C (x t) * columns p t) =
      ∑ i, linearForm (Matrix.of fun a b => x (a,b)) i * pderiv i p := by
  simp only [Fintype.sum_prod_type,columns,linearForm,Matrix.of_apply,Finset.sum_mul,mul_assoc]

theorem linear_syzygy (F : Equation N A) (M : Matrix (Fin N) (Fin N) A)
    (h : ∑ i, linearForm M i * pderiv i F.form = 0) : M = 0 := by
  suffices (fun t : Fin N × Fin N => M t.1 t.2) = 0 by
    ext i j
    exact congrFun this (i,j)
  apply polynomial_kernel_of_fibres (columns F.form)
  · intro I hI x hx
    let := Ideal.Quotient.field I
    have he : (fun t => map (Ideal.Quotient.mk I) (columns F.form t)) =
        columns (F.base (Ideal.Quotient.mk I)).form := by
      funext t
      simp only [columns,Equation.base,map_mul,map_X,pderiv_map]
    have hm := field_syzygy (F.base (Ideal.Quotient.mk I))
      (Matrix.of fun i j => x (i,j)) (by
        rw [← columns_apply,← he]
        exact hx)
    funext t
    exact congrFun (congrFun hm t.1) t.2
  · rw [columns_apply]
    exact h

end NcCubic.Paper.ProjectiveAut
