/- Adjugate substitution in a block frame, polynomial even at singular
matrices. The determinant cube is absorbed by the free coefficients. -/
module
public import NcCubic.PaperRelativeAmbient
public import NcCubic.PaperLogDescent
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Module BlockRank Matrix Family

abbrev Square (N : ℕ) (A : Type) := Matrix (Fin N) (Fin N) A
abbrev Frame (N k m : ℕ) := Basis (BlockIndex k m) ℂ (CoordinateSpace N)
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m) (b : Frame N k m)

def columns : Square N ℂ := Matrix.of fun i j => b (e j) i

theorem det_columns : (columns e b).det ≠ 0 := by
  let Y := Matrix.of fun j (l : Fin N) => b.repr (Pi.single l 1) (e j)
  have he : columns e b * Y = 1 := by
    ext i l
    rw [mul_apply,one_apply]
    change ∑ j, b (e j) i * b.repr (Pi.single l 1) (e j) = _
    rw [e.sum_comp (fun j => b j i * b.repr (Pi.single l 1) j),
      basis_matrix_inverse_left,Pi.single_apply]
  have hd := congrArg Matrix.det he
  rw [det_mul,det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

theorem exists_frame {M : Square N ℂ} (h : M.det ≠ 0) : ∃ b, columns e b = M := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent (linearIndependent_cols_of_det_ne_zero h)
  refine ⟨b.reindex e,?_⟩
  ext i j
  simp only [columns,of_apply,Basis.reindex_apply,Equiv.symm_apply_apply,
    b,coe_basisOfPiSpaceOfLinearIndependent]
  rfl

def standard : Frame N k m := (Pi.basisFun ℂ (Fin N)).reindex e

theorem columns_standard : columns e (standard e) = 1 := by
  ext i j
  simp [columns,standard,Pi.single_apply,Matrix.one_apply]

variable {R : Type} [CommRing R] [Algebra ℂ R]

def substitute (M : Square N R) : Poly k m →ₐ[ℂ] Form N R :=
  aeval (linearForm M.adjugate ∘ e.symm)

theorem substitute_map (M : Square N R) (f : R →ₐ[ℂ] ℂ) (p : Poly k m) :
    mapAlgHom f (substitute e M p) = substitute e (f.toRingHom.mapMatrix M) p := by
  rw [substitute,comp_aeval_apply,substitute]
  congr 2
  funext j
  rw [Function.comp_apply,Function.comp_apply,linearForm,linearForm,
    mapAlgHom_apply,map_sum,← RingHom.map_adjugate]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_C,map_X]; rfl

theorem substitute_degree (M : Square N ℂ) {p : Poly k m} (hp : p.IsHomogeneous 3) :
    (substitute e M p).IsHomogeneous 3 := by
  simpa only [substitute,one_mul] using hp.aeval (linearForm M.adjugate ∘ e.symm)
    (fun j => linearForm_degree _ _)

theorem substitute_one (p : Poly k m) :
    substitute e (1 : Square N ℂ) p = rename e.symm p := by
  have he : substitute e (1 : Square N ℂ) = rename e.symm := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [substitute,linearForm,Matrix.one_apply,ite_mul]
  rw [he]

theorem in_basis {p : Poly k m} (hp : p.IsHomogeneous 3) :
    polynomialInBasis (substitute e (columns e b) p) b = (columns e b).det ^ 3 • p := by
  let M := columns e b
  apply MvPolynomial.funext
  intro y
  let z := y ∘ e
  have he : b.equivFun.symm y = M *ᵥ z := by
    ext i
    rw [Basis.equivFun_symm_apply, Finset.sum_apply]
    rw [← e.sum_comp (fun j => (y j • b j) i)]
    simp [z,Matrix.mulVec,dotProduct,M,columns,mul_comm]
  have hz : (fun j => aeval (R := ℂ) (b.equivFun.symm y)
      ((linearForm M.adjugate ∘ e.symm) j)) = M.det • y := by
    funext j
    rw [he]
    have hi := congrFun (show M.adjugate *ᵥ M *ᵥ z = M.det • z by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]) (e.symm j)
    simpa [linearForm,Matrix.mulVec,dotProduct,z] using hi
  rw [eval_inBasis,substitute,← aeval_eq_eval (b.equivFun.symm y),
    aeval_eq_bind₁ (linearForm M.adjugate ∘ e.symm),aeval_bind₁,hz,aeval_eq_eval,
    Log.homogeneous_eval hp,smul_eq_C_mul,map_mul,eval_C]

theorem substitute_iff (F : CubicPolynomial N) :
    (∃ p, substitute e (columns e b) (pack k m p) = F) ↔
      ∃ p, pack k m p = polynomialInBasis F b := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(map_smul (pack k m) _ p).trans (in_basis e b (pack_degree p)).symm⟩
  · rintro ⟨p,hp⟩
    refine ⟨((columns e b).det ^ 3)⁻¹ • p,(polynomialBasisEquiv b).injective ?_⟩
    rw [polynomialBasisEquiv_apply,polynomialBasisEquiv_apply,in_basis e b (pack_degree _),
      map_smul,hp,smul_inv_smul₀ (pow_ne_zero _ (det_columns e b))]

end NcCubic.Paper.Relative
