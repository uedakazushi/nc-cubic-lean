/- Products of the two affine schemes in the complementary triples
of variables of a split cubic. -/
module
public import NcCubic.PaperEllipticForms
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Singular
open MvPolynomial
open Join (slot)
open scoped TensorProduct
set_option maxHeartbeats 800000

variable (s t : Fin 2) (I J : Ideal T)

def productIdeal : Ideal S :=
  I.map (rename (slot s)) ⊔ J.map (rename (slot t))

namespace Product
abbrev Pair := (T ⧸ I) ⊗[ℂ] (T ⧸ J)

def left : T →ₐ[ℂ] Pair I J :=
  Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ ℂ I)

def right : T →ₐ[ℂ] Pair I J :=
  Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ ℂ J)

def splitMap : S →ₐ[ℂ] Pair I J :=
  aeval (Sum.elim (fun a => if a.1 = s then left I J (X a.2) else right I J (X a.2))
    (fun i => Fin.elim0 i))

theorem splitMap_left : (splitMap s I J).comp (rename (slot s)) = left I J := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [splitMap, slot]

variable {s t} (hst : s ≠ t)

include hst in
theorem splitMap_right : (splitMap s I J).comp (rename (slot t)) = right I J := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [splitMap, slot, hst.symm]

include hst in
theorem ker_splitMap : productIdeal s t I J ≤ RingHom.ker (splitMap s I J) := by
  rw [productIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  constructor
  · intro p hp
    change (splitMap s I J).comp (rename (slot s)) p = 0
    rw [splitMap_left]
    simp only [left, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · intro p hp
    change (splitMap s I J).comp (rename (slot t)) p = 0
    rw [splitMap_right I J hst]
    simp only [right, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

def toTensor (hst : s ≠ t) : S ⧸ productIdeal s t I J →ₐ[ℂ] Pair I J :=
  Ideal.Quotient.liftₐ _ (splitMap s I J) (fun _ hp =>
    RingHom.mem_ker.mp (ker_splitMap I J hst hp))

include hst in
theorem toTensor_mk : (toTensor I J hst).comp (Ideal.Quotient.mkₐ ℂ _) = splitMap s I J :=
  Ideal.Quotient.liftₐ_comp _ _ _

variable (s t)

def fromLeft : T ⧸ I →ₐ[ℂ] S ⧸ productIdeal s t I J :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (rename (slot s)))
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show I.map (rename (slot s)) ≤ productIdeal s t I J from le_sup_left)
        (Ideal.mem_map_of_mem (rename (slot s)) hp)))

def fromRight : T ⧸ J →ₐ[ℂ] S ⧸ productIdeal s t I J :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (rename (slot t)))
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J.map (rename (slot t)) ≤ productIdeal s t I J from le_sup_right)
        (Ideal.mem_map_of_mem (rename (slot t)) hp)))

def fromTensor : Pair I J →ₐ[ℂ] S ⧸ productIdeal s t I J :=
  Algebra.TensorProduct.lift (fromLeft s t I J) (fromRight s t I J)
    (fun _ _ => Commute.all _ _)

theorem fromTensor_left : (fromTensor s t I J).comp (left I J) =
    (Ideal.Quotient.mkₐ ℂ _).comp (rename (slot s)) := by
  rw [left, ← AlgHom.comp_assoc, fromTensor, Algebra.TensorProduct.lift_comp_includeLeft]
  exact Ideal.Quotient.liftₐ_comp _ _ _

theorem fromTensor_right : (fromTensor s t I J).comp (right I J) =
    (Ideal.Quotient.mkₐ ℂ _).comp (rename (slot t)) := by
  rw [right, ← AlgHom.comp_assoc, fromTensor, Algebra.TensorProduct.lift_comp_includeRight']
  exact Ideal.Quotient.liftₐ_comp _ _ _

variable {s t}
include hst

theorem to_from :
    (toTensor I J hst).comp (fromTensor s t I J) = AlgHom.id ℂ (Pair I J) := by
  apply Algebra.TensorProduct.ext
  · apply Ideal.Quotient.algHom_ext ℂ
    change (toTensor I J hst).comp ((fromTensor s t I J).comp (left I J)) = left I J
    rw [fromTensor_left, ← AlgHom.comp_assoc, toTensor_mk, splitMap_left]
  · apply Ideal.Quotient.algHom_ext ℂ
    change (toTensor I J hst).comp ((fromTensor s t I J).comp (right I J)) = right I J
    rw [fromTensor_right, ← AlgHom.comp_assoc, toTensor_mk,
      splitMap_right I J hst]

theorem from_to :
    (fromTensor s t I J).comp (toTensor I J hst) =
      AlgHom.id ℂ (S ⧸ productIdeal s t I J) := by
  apply Ideal.Quotient.algHom_ext ℂ
  rw [AlgHom.comp_assoc, toTensor_mk, AlgHom.id_comp]
  apply MvPolynomial.algHom_ext
  rintro (⟨r, j⟩ | e)
  · by_cases h : r = s
    · subst r
      have h' := DFunLike.congr_fun (fromTensor_left s t I J) (X j)
      simpa [splitMap, slot] using h'
    · have hr : r = t := by omega
      subst r
      have h' := DFunLike.congr_fun (fromTensor_right s t I J) (X j)
      simpa [splitMap, slot, h] using h'
  · exact Fin.elim0 e

end Product
open Product

def productEquiv {s t : Fin 2} (hst : s ≠ t) :
    (S ⧸ productIdeal s t I J) ≃ₐ[ℂ] (T ⧸ I) ⊗[ℂ] (T ⧸ J) :=
  AlgEquiv.ofAlgHom (toTensor I J hst) (fromTensor s t I J)
    (to_from I J hst) (from_to I J hst)

end NcCubic.Paper.Split.Singular
