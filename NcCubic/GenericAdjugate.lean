/- No denominators are needed in a polynomial parametrization of
the cubics in an incidence chart. Substitute the adjugate, and absorb
the cube of the determinant into the freely varying coefficients. -/
module
public import NcCubic.GenericSize
public import NcCubic.PaperLogDescent
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open Module MvPolynomial BlockRank Matrix

variable {N m : ℕ} (e : Fin N ≃ BlockIndex 2 m)
    (b : Basis (BlockIndex 2 m) ℂ (CoordinateSpace N))

def columns : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => b (e j) i

theorem det_nonzero : (columns e b).det ≠ 0 := by
  let Y := Matrix.of fun j (l : Fin N) => b.repr (Pi.single l 1) (e j)
  have h : columns e b * Y = 1 := by
    ext i l
    rw [mul_apply,one_apply]
    change ∑ j, b (e j) i * b.repr (Pi.single l 1) (e j) = _
    rw [e.sum_comp (fun j => b j i * b.repr (Pi.single l 1) j),
      basis_matrix_inverse_left,Pi.single_apply]
  have hd := congrArg det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

variable {R : Type} [CommRing R] [Algebra ℂ R]

def changeBy (M : Matrix (Fin N) (Fin N) R) :
    Poly 2 m →ₐ[ℂ] MvPolynomial (Fin N) R :=
  aeval fun j => ∑ i, C (M.adjugate (e.symm j) i) * X i

theorem cofactor_evaluation (F : CubicPolynomial N) (hF : F.IsHomogeneous 3) :
    changeBy e (columns e b) (polynomialInBasis F b) = C ((columns e b).det^3) * F := by
  let M := columns e b
  apply MvPolynomial.funext
  intro x
  let z := M.adjugate *ᵥ x
  let y : Space 2 m := z ∘ e.symm
  have hy : b.equivFun.symm y = M.det • x := by
    have he : b.equivFun.symm y = M *ᵥ z := by
      ext i
      rw [Basis.equivFun_symm_apply, Finset.sum_apply]
      rw [← e.sum_comp (fun j => (y j • b j) i)]
      simp [y,Matrix.mulVec,dotProduct,M,columns,mul_comm]
    rw [he,show z = _ from rfl, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rw [changeBy, ← aeval_eq_eval x, aeval_eq_bind₁
    (fun j => ∑ i, C ((columns e b).adjugate (e.symm j) i) * X i),aeval_bind₁]
  have hz : (fun j => aeval (R := ℂ) x
      (∑ i, C ((columns e b).adjugate (e.symm j) i) * X i)) = y := by
    funext j
    simp [y,z,M,Matrix.mulVec,dotProduct]
  rw [hz,aeval_eq_eval,eval_inBasis,hy,Log.homogeneous_eval hF, map_mul,aeval_C,
    aeval_eq_eval]
  rfl

theorem changeBy_map (M : Matrix (Fin N) (Fin N) R) (f : R →ₐ[ℂ] ℂ) (p : Poly 2 m) :
    mapAlgHom f (changeBy e M p) = changeBy e (f.toRingHom.mapMatrix M) p := by
  rw [changeBy,comp_aeval_apply,changeBy]
  congr 2
  funext j
  rw [mapAlgHom_apply,map_sum,← RingHom.map_adjugate]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_C,map_X]; rfl

theorem image (F : CubicPolynomial N) (hF : F.IsHomogeneous 3)
    (h : polynomialInBasis F b ∈ Allowed m) :
    ∃ P : Allowed m, changeBy e (columns e b) P.val = F := by
  let d := (columns e b).det ^ 3
  have hd : d ≠ 0 := pow_ne_zero _ (det_nonzero e b)
  refine ⟨d⁻¹ • (⟨_,h⟩ : Allowed m),?_⟩
  rw [Submodule.coe_smul_of_tower,map_smul]
  change d⁻¹ • changeBy e (columns e b) (polynomialInBasis F b) = _
  rw [cofactor_evaluation e b F hF,smul_eq_C_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ hd,
    map_one,one_mul]

end NcCubic.Paper.Generic
