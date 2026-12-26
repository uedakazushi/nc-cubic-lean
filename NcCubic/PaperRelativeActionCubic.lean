/- Polynomial action on cubics using the negative third tensor
power coordinates. -/
module
public import NcCubic.PaperRelativeActionTriple
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
attribute [local instance] coeffFintype
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def monomialAction (x : Tuple N A) (t : Fin N × Fin N × Fin N) (r : A) : Form N A :=
  ∑ i, ∑ j, ∑ k, C (third x false (i,t.1) (j,t.2.1) (k,t.2.2) * r) * X i * X j * X k

def cubic (x : Tuple N A) (F : Form N A) : Form N A :=
  ∑ d, monomialAction x (triple d) (coefficients F d)

theorem monomialAction_raw (g : Change N A) (d : Coeff N) (r : A) :
    monomialAction (raw g) (triple d) r = Change.cubic g (monomial d.val r) := by
  rw [monomial_triple,Change.cubic]
  simp only [map_mul,transform_C,transform_X,linearForm]
  conv_rhs => rhs; lhs; lhs; rw [Finset.mul_sum]
  conv_rhs => rhs; lhs; rw [Finset.sum_mul_sum]
  simp only [monomialAction,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [third_raw,entry,direct,Matrix.transpose_apply,weight,Bool.false_eq_true,ite_false,
    map_mul]
  ring

theorem cubic_raw (g : Change N A) {F : Form N A} (hF : F.IsHomogeneous 3) :
    cubic (raw g) F = Change.cubic g F := by
  conv_rhs => rw [← ofCoeffs_coefficients hF]
  simp only [cubic,ofCoeffs,monomialAction_raw,Change.cubic,map_sum,Finset.mul_sum]

theorem cubic_base (f : A →+* B) (x : Tuple N A) (F : Form N A) :
    map f (cubic x F) = cubic (f ∘ x) (map f F) := by
  simp only [cubic,monomialAction,map_sum,map_mul,map_C,map_X,coefficients,coeff_map,third,
    Function.comp_apply]

end NcCubic.Paper.RelativeGroup
