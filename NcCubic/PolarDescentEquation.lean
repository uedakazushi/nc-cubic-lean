/- Descend the coefficients and a finite certificate of the relative
smooth-gradient condition simultaneously. This works for nonreduced
bases and makes no assumption on the residue fields. -/
module
public import NcCubic.PaperFamilyEquation
public import Mathlib.RingTheory.FiniteType

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- Each variable has a power in the ideal of partial derivatives.
The coefficients of these identities suffice for descent. -/
theorem equation_over (F : Equation N A) :
    ∃ S : Subalgebra ℂ A, S.FG ∧ ∀ T : Subalgebra ℂ A, S ≤ T →
      ∃ F₀ : Equation N T, F = F₀.base T.val.toRingHom := by
  classical
  have h (i : Fin N) : ∃ (r : ℕ) (c : Fin N → Form N A),
      ∑ j, c j * pderiv j F.form = X i ^ r := by
    obtain ⟨r,hr⟩ := F.smooth i
    exact ⟨r,Ideal.mem_span_range_iff_exists_fun.mp hr⟩
  choose r c hc using h
  let W := F.form.coeffs ∪ Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun j => (c i j).coeffs
  refine ⟨Algebra.adjoin ℂ (W : Set A),Subalgebra.fg_adjoin_finset W,?_⟩
  intro T hT
  let f := T.val.toRingHom
  have inj : Function.Injective f := Subtype.val_injective
  have lift (P : Form N A) (hP : P.coeffs ⊆ W) : ∃ Q, map f Q = P := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x,hT (Algebra.subset_adjoin (hP hx))⟩,rfl⟩
  obtain ⟨G,hG⟩ := lift F.form Finset.subset_union_left
  have hdeg : G.IsHomogeneous 3 := by
    intro d hd
    apply F.homogeneous
    rw [← hG,coeff_map]
    exact fun he => hd (inj (he.trans (map_zero f).symm))
  have hs : SmoothGradient G := by
    intro i
    have hc' (j : Fin N) : ∃ Q, map f Q = c i j := by
      refine lift _ ?_
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩⟩)
    choose b hb using hc'
    refine ⟨r i,Ideal.mem_span_range_iff_exists_fun.mpr ⟨b,?_⟩⟩
    apply map_injective f inj
    simp only [map_sum,map_mul,← pderiv_map,hG,hb,map_pow,map_X]
    exact hc i
  exact ⟨⟨G,hdeg,hs⟩,Equation.ext hG.symm⟩

theorem equations_over (F G : Equation N A) :
    ∃ S : Subalgebra ℂ A, S.FG ∧ ∃ F₀ G₀ : Equation N S,
      F = F₀.base S.val.toRingHom ∧ G = G₀.base S.val.toRingHom := by
  obtain ⟨S,hS,u⟩ := equation_over F
  obtain ⟨T,hT,v⟩ := equation_over G
  obtain ⟨F₀,hF⟩ := u (S ⊔ T) le_sup_left
  obtain ⟨G₀,hG⟩ := v (S ⊔ T) le_sup_right
  exact ⟨S ⊔ T,hS.sup hT,F₀,G₀,hF,hG⟩

end NcCubic.Paper.Moving
