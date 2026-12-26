/- Polynomial columns have finite support. Thus the determinant
criterion applies also to a polynomial-valued differential. -/
module
public import NcCubic.PaperFamilyExact

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
open scoped Matrix

variable {A σ ι : Type*} [CommRing A] [Fintype ι]

def evaluateColumns (v : ι → MvPolynomial σ A) (x : ι → A) :=
  ∑ i, C (x i) * v i

theorem polynomial_exact_of_fibres (v : ι → MvPolynomial σ A) (S : Submodule A (ι → A))
    (hs : ∀ y ∈ S, evaluateColumns v y = 0)
    (hlift : ∀ (I : Ideal A), I.IsMaximal → ∀ z : ι → A ⧸ I,
      evaluateColumns (fun i => map (Ideal.Quotient.mk I) (v i)) z = 0 →
        ∃ y ∈ S, (Ideal.Quotient.mk I) ∘ y = z)
    (x : ι → A) (hx : evaluateColumns v x = 0) : x ∈ S := by
  classical
  let s := Finset.univ.biUnion fun i => (v i).support
  let M : Matrix s ι A := Matrix.of fun d i => (v i).coeff d.val
  have hm (w : ι → A) (hw : evaluateColumns v w = 0) : M *ᵥ w = 0 := by
    funext d
    have h := congrArg (fun p : MvPolynomial σ A => p.coeff d.val) hw
    simp only [evaluateColumns,coeff_sum,coeff_C_mul] at h
    change ∑ i, (v i).coeff d.val * w i = 0
    simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_comm] using h
  refine exact_of_fibres M S (fun y hy => hm y (hs y hy)) ?_ x (hm x hx)
  intro I hI y hy
  apply hlift I hI y
  apply MvPolynomial.ext
  intro d
  rw [evaluateColumns,coeff_sum]
  by_cases hd : d ∈ s
  · have h := congrFun hy ⟨d,hd⟩
    change ∑ i, Ideal.Quotient.mk I ((v i).coeff d) * y i = 0 at h
    simp only [coeff_C_mul,coeff_map]
    simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,mul_comm] using h
  · apply Finset.sum_eq_zero
    intro i _
    have hn : (v i).coeff d = 0 := by
      by_contra h
      exact hd (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem_support_iff.mpr h⟩)
    rw [coeff_C_mul,coeff_map,hn,map_zero,mul_zero]

end NcCubic.Paper.Family
