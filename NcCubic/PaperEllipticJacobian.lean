/- Both directions of the Jacobian criterion for the complete
intersection charts. The fibre computation follows
Geometry/HypersurfacePresentation.lean and StacksFrontier/RingTheory/
Smooth/PlaneHypersurface.lean (Apache-2.0). -/
module

public import NcCubic.PaperZeroCICriterion
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial ResidualZero

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ ℂ

abbrev image (I : Ideal A) (q : Ideal (A ⧸ I)) [q.IsPrime] : A →ₐ[ℂ] q.ResidueField :=
  (IsScalarTower.toAlgHom ℂ (A ⧸ I) q.ResidueField).comp (Ideal.Quotient.mkₐ ℂ I)

omit [Fintype σ] in
theorem image_zero (I : Ideal A) (q : Ideal (A ⧸ I)) [q.IsPrime] (x : A) :
    image I q x = 0 ↔ x ∈ q.comap (Ideal.Quotient.mk I) :=
  Ideal.algebraMap_residueField_eq_zero

theorem jacobian (r : ι → A) (I : Ideal A) (he : Ideal.span (Set.range r) = I)
    (hd : ringKrullDim (A ⧸ I) + Nat.card ι = Nat.card σ) (q : Ideal (A ⧸ I)) [q.IsPrime] :
    Algebra.IsSmoothAt ℂ q ↔ FullRank r (image I q) := by
  classical
  subst I
  let I := Ideal.span (Set.range r)
  let B := A ⧸ I
  let φ := image I q
  have hf (p : Ideal ℂ) [p.IsPrime] (_ : Nontrivial (p.Fiber B)) :
      ringKrullDim (p.Fiber B) + Nat.card ι = Nat.card σ := by
    have hp : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right (Ideal.IsPrime.ne_top ‹_›)
    subst hp
    have hb : Function.Bijective (algebraMap ℂ ((⊥ : Ideal ℂ).ResidueField)) :=
      ⟨(algebraMap ℂ _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
    let e : ℂ ≃ₐ[ℂ] (⊥ : Ideal ℂ).ResidueField := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
    let E : (⊥ : Ideal ℂ).Fiber B ≃ₐ[ℂ] B :=
      (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℂ _)
    rw [ringKrullDim_eq_of_ringEquiv E.toRingEquiv]
    exact hd
  rw [Algebra.Presentation.isSmoothAt_iff_exists_jacobian_notMem
    (Algebra.Presentation.naive (v := r)) hf q]
  let M := fun e : ι ↪ σ => Matrix.of fun i j => φ (pderiv (e i) (r j))
  have hm (e : ι ↪ σ) :
      (Algebra.PreSubmersivePresentation.mk (Algebra.Presentation.naive (v := r))
        e e.injective).jacobian ∉ q ↔ (M e).det ≠ 0 := by
    let P := Algebra.PreSubmersivePresentation.naive (v := r) e e.injective
    have hP : algebraMap P.Ring B = Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [Algebra.Generators.algebraMap_apply, aeval_C]
        rfl
      · intro i
        rw [Algebra.Generators.algebraMap_apply, aeval_X]
        rfl
    change P.jacobian ∉ q ↔ _
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hP,
      ← Ideal.algebraMap_residueField_eq_zero]
    change φ P.jacobiMatrix.det ≠ 0 ↔ _
    rw [AlgHom.map_det]
    have heq : φ.mapMatrix P.jacobiMatrix = M e := by
      ext i j
      simp [P,M]
    rw [heq]
  simp_rw [hm]
  refine ⟨?_,minor r φ⟩
  rintro ⟨e,he⟩ c hc j
  have hc' : c = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero he
    rw [Matrix.mulVec_zero]
    funext i
    simpa only [Matrix.mulVec,dotProduct,M,Matrix.of_apply,Pi.zero_apply,mul_comm] using hc (e i)
  exact congrFun hc' j

end NcCubic.Paper.Split
