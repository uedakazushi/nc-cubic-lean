/- A homogeneous cubic as a sum of products of three variables. -/
module
public import NcCubic.PaperRelativeGroupFunctor
public import NcCubic.PaperFamilyCoefficients
import Mathlib.Data.Finsupp.Multiset

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A]

theorem ordered_triple (d : Coeff N) :
    ∃ t : Fin N × Fin N × Fin N, d.val = Finsupp.single t.1 1 +
      Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1 := by
  have hc : d.val.toMultiset.card = 3 := (Finsupp.card_toMultiset _).trans d.property
  obtain ⟨a,b,c,he⟩ := Multiset.card_eq_three.mp hc
  refine ⟨(a,b,c),?_⟩
  have hs : d.val.toMultiset = {a} + ({b} + {c}) := by
    rw [Multiset.singleton_add,Multiset.singleton_add]; exact he
  rw [← Finsupp.toMultiset_toFinsupp d.val,hs]
  simp only [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,add_assoc]

def triple (d : Coeff N) := (ordered_triple d).choose

theorem monomial_triple (d : Coeff N) (r : A) :
    monomial d.val r =
      C r * X (triple d).1 * X (triple d).2.1 * X (triple d).2.2 := by
  rw [(ordered_triple d).choose_spec,monomial_add_single,monomial_add_single,
    pow_one,pow_one,C_mul_X_eq_monomial]
  rfl

end NcCubic.Paper.RelativeGroup
