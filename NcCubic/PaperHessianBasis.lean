/- Put the two complementary planes into the two labelled blocks
and recover the cubic decomposition from the mixed second derivatives. -/
module

public import NcCubic.PaperHessianTensor
public import NcCubic.PaperHessianForms
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module MvPolynomial
open Join (slot)

def index : (Fin 3 ⊕ Fin 3) ≃ Split.Coord where
  toFun := Sum.elim (slot 0) (slot 1)
  invFun := Sum.elim (fun p => if p.1 = 0 then .inl p.2 else .inr p.2) Fin.elim0
  left_inv := by rintro (i|i) <;> simp [slot]
  right_inv := by
    rintro (⟨s,i⟩|j)
    · fin_cases s <;> simp [slot]
    · exact Fin.elim0 j

theorem basis {P K : Submodule ℂ V} (hp : finrank ℂ P = 3) (hc : IsCompl P K) :
    ∃ b : Split.Basis, (∀ i, b (slot 0 i) ∈ P) ∧ (∀ i, b (slot 1 i) ∈ K) := by
  have hk : finrank ℂ K = 3 := by
    have he := Submodule.finrank_add_eq_of_isCompl hc
    rw [hp,show finrank ℂ V = 6 by simp [V,CoordinateSpace]] at he
    exact Nat.add_left_cancel (show 3 + finrank ℂ K = 3 + 3 from he)
  let b := finBasisOfFinrankEq ℂ P hp
  let c := finBasisOfFinrankEq ℂ K hk
  let e := Submodule.prodEquivOfIsCompl P K hc
  refine ⟨((b.prod c).map e).reindex index,?_,?_⟩
  · intro i
    rw [Module.Basis.reindex_apply,Module.Basis.map_apply,
      show index.symm (slot 0 i) = .inl i by simp [index,slot]]
    simp [e]
  · intro i
    rw [Module.Basis.reindex_apply,Module.Basis.map_apply,
      show index.symm (slot 1 i) = .inr i by simp [index,slot]]
    simp [e]

variable {F : CubicPolynomial 6} (hF : F.IsHomogeneous 3)
    (hi : HasIsolatedGradientZero F)

theorem mixed (b : Split.Basis) (i j : Split.Coord) (h : third hF (b i) (b j) = 0) :
    pderiv i (pderiv j (polynomialInBasis F b)) = 0 := by
  have hz : directionalDerivative (b i) (directionalDerivative (b j) F) = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [BlockHessian.eval_directional_second,map_zero]
    change third hF p (b i) (b j) = 0
    rw [swap hF]
    change CubicDifferential.hessianForm F (b i) p (b j) = 0
    rw [CubicDifferential.hessianForm_symm]
    exact LinearMap.congr_fun h p
  have he := congrArg (fun G => polynomialInBasis G b) hz
  rw [polynomialInBasis_directionalDerivative,polynomialInBasis_directionalDerivative] at he
  simpa only [← polynomialBasisEquiv_apply,map_zero] using he

include hi hF in
theorem separate (h : ContainsPlane F) : Separated F := by
  obtain ⟨P,hp⟩ := (plane_iff hF).mp h
  obtain ⟨K,hc,hpk⟩ := split (cubic hF hi) hp
  obtain ⟨b,hb,hb'⟩ := basis hp.dim hc
  have hv (s t : Fin 2) (hst : s ≠ t) (i j : Fin 3) :
      pderiv (.inl (s,i)) (pderiv (.inl (t,j)) (polynomialInBasis F b)) = 0 := by
    apply mixed hF b
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · exact hpk _ (hb i) _ (hb' j)
    · rw [swap hF]
      exact hpk _ (hb j) _ (hb' i)
    · exact (hst rfl).elim
  obtain ⟨f,hf,he⟩ := PolynomialBlocks.decomposition_of_mixed_derivatives (by decide) _
    (BlockHessian.homogeneous_in_basis hF b) hv
  obtain ⟨g,hg,e,_⟩ := from_blocks hi b f hf he
  exact ⟨b,g,hg,e⟩

end NcCubic.Paper.HessianPlane
