/- Actual tensor-product base change of each coordinate ring of the
relative hypersurface. -/
module
public import NcCubic.PaperFamilyNaturality
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
open scoped TensorProduct
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
   (F : Equation N A)

theorem extended_chartIdeal (i : Fin N) :
    (F.base (algebraMap A B)).chartIdeal i =
      ((F.chartIdeal i).map (Algebra.TensorProduct.includeRight (A := B) (R := A)).toRingHom).map
        (algebraTensorAlgEquiv (σ := Fin N) A B).toRingEquiv.toRingHom := by
  rw [Ideal.map_map]
  have he : (map (algebraMap A B) : Form N A →+* Form N B) =
      (algebraTensorAlgEquiv A B).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (A := B) (R := A)).toRingHom := by
    apply RingHom.ext
    intro p
    change map (algebraMap A B) p = algebraTensorAlgEquiv A B (1 ⊗ₜ[A] p)
    rw [algebraTensorAlgEquiv_tmul,one_smul]
  rw [← he,chartIdeal,chartIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    map_sub,map_X,map_one]
  rfl

def chartBase (i : Fin N) :
    B ⊗[A] F.Chart i ≃ₐ[B] (F.base (algebraMap A B)).Chart i :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := A) B _ B (F.chartIdeal i)).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv A B) (F.extended_chartIdeal i))

theorem chartBase_apply (i : Fin N) (x : F.Chart i) :
    F.chartBase i ((1 : B) ⊗ₜ[A] x) = F.baseChart (algebraMap A B) i x := by
  obtain ⟨p,rfl⟩ := F.chart_surjective i x
  rw [baseChart_chart,← one_smul B (map (algebraMap A B) p),← algebraTensorAlgEquiv_tmul]
  rfl

end NcCubic.Paper.Family.Equation
