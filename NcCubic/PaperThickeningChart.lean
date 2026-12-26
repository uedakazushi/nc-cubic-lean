/- Degree-one charts of arbitrary graded rings, including homogeneous quotients. -/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.DegreeOneChart
open HomogeneousLocalization

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} (hs : s ∈ 𝒜 1)
include hs

/-- Divide a homogeneous element of degree n by the nth power of s. -/
def divide (n : ℕ) : 𝒜 n →+ Away 𝒜 s where
  toFun a := Away.mk 𝒜 hs n a (by simp)
  map_zero' := by
    apply val_injective
    rw [Away.val_mk, val_zero]
    exact Localization.mk_zero _
  map_add' a b := by
    apply val_injective
    rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp
    ring

/-- Dehomogenization into the standard projective chart ring. -/
def dehom : A →+* Away 𝒜 s :=
  (DirectSum.toSemiring (divide 𝒜 hs)
    (by
      apply val_injective
      change (Away.mk 𝒜 hs 0 1 _).val = _
      rw [Away.val_mk, val_one]
      simp)
    (by
      intro i j a b
      apply val_injective
      simp only [divide, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SetLike.coe_gMul,
        val_mul, Away.val_mk, Localization.mk_mul]
      congr 1
      exact Subtype.ext (pow_add s i j))).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem dehom_of_mem {a : A} {n : ℕ} (ha : a ∈ 𝒜 n) :
    dehom 𝒜 hs a = Away.mk 𝒜 hs n a (by simpa using ha) := by
  rw [dehom, RingHom.comp_apply]
  have hd : (DirectSum.decomposeRingEquiv 𝒜).toRingHom a =
      DirectSum.of (fun i => 𝒜 i) n ⟨a, ha⟩ := DirectSum.decompose_of_mem 𝒜 ha
  rw [hd, DirectSum.toSemiring_of]
  rfl

theorem dehom_self : dehom 𝒜 hs s = 1 := by
  rw [dehom_of_mem 𝒜 hs hs]
  apply val_injective
  rw [Away.val_mk, val_one]
  simp


theorem dehom_surjective : Function.Surjective (dehom 𝒜 hs) := by
  intro x
  obtain ⟨n,a,h,rfl⟩ := Away.mk_surjective 𝒜 hs x
  exact ⟨a, dehom_of_mem 𝒜 hs (n := n) (by simpa using h)⟩

omit hs in
theorem quotient_one (s : A) :
    Ideal.Quotient.mk (Ideal.span {s - 1}) s = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {s - 1})), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- The inverse chart map sends a homogeneous fraction to its numerator modulo s−1. -/
def specialize : Away 𝒜 s →+* A ⧸ Ideal.span ({s - 1} : Set A) :=
  (Localization.awayLift (Ideal.Quotient.mk (Ideal.span {s - 1})) s
    (by rw [quotient_one]; exact isUnit_one)).comp (algebraMap (Away 𝒜 s) (Localization.Away s))

theorem specialize_dehom (a : A) :
    specialize 𝒜 (s := s) (dehom 𝒜 hs a) = Ideal.Quotient.mk (Ideal.span {s - 1}) a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous i a =>
    rw [dehom_of_mem 𝒜 hs a.2, specialize, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_apply, Away.val_mk,
      Localization.awayLift_mk _ _ _ 1 (by rw [quotient_one, mul_one])]
    simp

theorem ker_dehom : RingHom.ker (dehom 𝒜 hs) = Ideal.span {s - 1} := by
  apply le_antisymm
  · intro a ha
    rw [RingHom.mem_ker] at ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← specialize_dehom 𝒜 hs, ha, map_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one, dehom_self, sub_self]

/-- Degree-zero localization at a degree-one section is precisely the affine slice s=1. -/
def chartEquiv : Away 𝒜 s ≃+* A ⧸ Ideal.span ({s - 1} : Set A) :=
  (RingHom.quotientKerEquivOfSurjective (dehom_surjective 𝒜 hs)).symm.trans
    (Ideal.quotEquivOfEq (ker_dehom 𝒜 hs))

theorem chartEquiv_dehom (a : A) :
    chartEquiv 𝒜 hs (dehom 𝒜 hs a) = Ideal.Quotient.mk _ a := by
  let e := RingHom.quotientKerEquivOfSurjective (dehom_surjective 𝒜 hs)
  change Ideal.quotEquivOfEq (ker_dehom 𝒜 hs) (e.symm (e (Ideal.Quotient.mk _ a))) = _
  rw [RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk]

section Quotient

variable {B : Type*} [CommRing B] (I : Ideal B)
  {τ : Type*} [SetLike τ (B ⧸ I)] [AddSubgroupClass τ (B ⧸ I)]
  (ℬ : ℕ → τ) [GradedRing ℬ] {t : B} (ht : Ideal.Quotient.mk I t ∈ ℬ 1)

/-- The affine chart of a graded quotient, with all equations in the original ring. -/
def quotientEquiv :
    Away ℬ (Ideal.Quotient.mk I t) ≃+* B ⧸ (I ⊔ Ideal.span {t - 1}) :=
  (chartEquiv ℬ ht).trans
    ((Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, map_sub, map_one])).trans
      (DoubleQuot.quotQuotEquivQuotSup _ _))

omit hs in
theorem quotientEquiv_dehom (b : B) :
    quotientEquiv I ℬ ht (dehom ℬ ht (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ b := by
  rw [quotientEquiv, RingEquiv.trans_apply, chartEquiv_dehom,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

end Quotient
end NcCubic.Paper.DegreeOneChart
