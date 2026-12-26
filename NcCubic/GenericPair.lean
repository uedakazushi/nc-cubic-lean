/- A higher-rank normal form implies the two-plane incidence, with
one entry of each active vector normalized to one. -/
module
public import NcCubic.GenericSize

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open MvPolynomial Module BlockRank CubicDifferential BlockHessian

abbrev Six := Fin 2 × Fin 3
variable {N m : ℕ} {F : CubicPolynomial N}

def Incidence (F : CubicPolynomial N) (m : ℕ) : Prop :=
  ∃ (b : Basis (BlockIndex 2 m) ℂ (CoordinateSpace N)) (p : Six → Fin N) (w : Fin m → Fin N),
    (∀ i, b (.inl i) (p i) = 1) ∧ (∀ j, b (.inr j) = Pi.basisFun ℂ _ (w j)) ∧
    polynomialInBasis F b ∈ Allowed m

theorem incidence (hn : N = m+6) (hF : F.IsHomogeneous 3) (hg : HasIsolatedGradientZero F)
    (D : BlockData F) (hk : 2 ≤ D.k) : Incidence F m := by
  let e : Fin 2 ↪ Fin D.k := Fin.castLEEmb hk
  let a : Six → BlockIndex D.k D.m := fun i => .inl (e i.1,i.2)
  have ha : Function.Injective a := by
    rintro ⟨s,i⟩ ⟨t,j⟩ he
    simp only [a, Sum.inl.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he
    exact Prod.ext he.1 he.2
  let v : Six → CoordinateSpace N := D.basis ∘ a
  have hv : LinearIndependent ℂ v := D.basis.linearIndependent.comp _ ha
  choose p hp using fun i => Function.ne_iff.mp (hv.ne_zero i)
  let c : Six → ℂˣ := fun i => (Units.mk0 (v i (p i)) (hp i))⁻¹
  obtain ⟨b,w,hb,hw⟩ := extend _ (hv.units_smul c)
    (m := m) (by simp [Six]; omega)
  have hess := (CubicJacobi.jacobi_iff_hessians_compatible F D.tensor hF hg).mp
    (normalForm_satisfiesJacobi _ _ D.form)
  have cross (s t : Fin 2) (hst : s ≠ t) (i j : Fin 3) :
      directionalDerivative (b (.inl (s,i))) (directionalDerivative (b (.inl (t,j))) F) = 0 := by
    apply MvPolynomial.funext
    intro x
    have h : hessianForm F x (v (s,i)) (v (t,j)) = 0 :=
      compatible_cross_zero _ D.basis D.block _ (hess x) _ _ (e.injective.ne hst) i j
    rw [eval_directional_second,hb,hb,map_zero]
    change hessianForm F x ((c (s,i) : ℂ) • v (s,i)) ((c (t,j) : ℂ) • v (t,j)) = 0
    rw [map_smul,map_smul,LinearMap.smul_apply,h,smul_zero,smul_zero]
  refine ⟨b,p,w,?_,hw,?_⟩
  · intro i
    rw [hb]
    change (↑(c i) : ℂ) * v i (p i) = 1
    exact inv_mul_cancel₀ (hp i)
  · have hm (s t : Fin 2) (hst : s ≠ t) (i j : Fin 3) :
        pderiv (.inl (s,i)) (pderiv (.inl (t,j)) (polynomialInBasis F b)) = 0 := by
      rw [← polynomialInBasis_directionalDerivative,← polynomialInBasis_directionalDerivative,
        cross s t hst]
      exact map_zero _
    obtain ⟨f,hf,he⟩ := PolynomialBlocks.decomposition_of_mixed_derivatives
      (by decide : 1 ≤ 2) _ (homogeneous_in_basis hF b) hm
    rw [he,Fin.sum_univ_two]
    exact ⟨(⟨f 0,hf 0⟩,⟨f 1,hf 1⟩),rfl⟩

end NcCubic.Paper.Generic
