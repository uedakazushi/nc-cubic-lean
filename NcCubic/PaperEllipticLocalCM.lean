/- Cohen--Macaulayness and the height comparison at every prime of
an affine slice. The identification of local rings uses the quotient
argument of StacksFrontier/RingTheory/Sequence/RegularLocus.lean
(Apache-2.0, ringKrullDim_fiberLocalRing_quotient). -/
module

public import NcCubic.PaperZeroCIDepth
public import StacksFrontier.RingTheory.Sequence.RegularLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry ResidualZero
open CriticalCover (GrIdeal CompleteIntersection)
open IsLocalRing (maximalIdeal)
open Stacks.HomogeneousIdeal (quotientGrading)
open Stacks.RegularSequence.FibrewiseLocus (isMaximalCohenMacaulay_of_ringEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

theorem local_cm (rs : List A) (hr : RingTheory.Sequence.IsWeaklyRegular A rs)
    (I : Ideal A) (he : Ideal.ofList rs = I) (q : Ideal (A ⧸ I)) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) ∧
      q.height + rs.length = (q.comap (Ideal.Quotient.mk I)).height := by
  let p := q.comap (Ideal.Quotient.mk I)
  let B := Localization.AtPrime p
  let J := I.map (algebraMap A B)
  let xs := rs.map (algebraMap A B)
  have hp : I ≤ p := by
    intro r h
    change Ideal.Quotient.mk I r ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h]
    exact q.zero_mem
  have hm : ∀ x ∈ xs, x ∈ maximalIdeal B := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p]
    exact Ideal.mem_map_of_mem _ (hp (he ▸ Ideal.subset_span hr))
  have hd : ringKrullDim A = (Fintype.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Semifield.toIsField ℂ), zero_add, Nat.card_eq_fintype_card]
  have hs : Ideal.ofList rs ≤ p := he.le.trans hp
  have hreg : RingTheory.Sequence.IsRegular B xs :=
    (Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular
      (k := ℂ) Cone.poly_cm (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) _ hd rs
        (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hs)
        ((dim_le rs hr).trans hd.le)).2 p hs B
  have hci := (Stacks.CohenMacaulay.RegularSequence.solution (Cone.poly_cm p) xs hm).2 hreg
  have H := hci.2 xs.length le_rfl
  have heq : Ideal.ofList xs = J := by rw [← Ideal.map_ofList,he]
  rw [List.take_length, heq, List.length_map] at H
  obtain ⟨hl,hcm,hdi⟩ := H
  have : q.LiesOver p := ⟨rfl⟩
  have ht : Algebra.algebraMapSubmonoid (A ⧸ I) p.primeCompl = q.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective (P := q) p Ideal.Quotient.mk_surjective
  have : IsLocalization.AtPrime (B ⧸ J) q := by
    rw [IsLocalization.AtPrime, ← ht]
    infer_instance
  let e : B ⧸ J ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv q.primeCompl (B ⧸ J) (Localization.AtPrime q)).toRingEquiv
  refine ⟨isMaximalCohenMacaulay_of_ringEquiv e hcm,?_⟩
  rw [e.ringKrullDim,IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
    IsLocalization.AtPrime.ringKrullDim_eq_height p B] at hdi
  exact_mod_cast hdi

theorem slice_local {I : GrIdeal σ} {ds : List ℕ} (hc : CompleteIntersection I ds)
    (a : σ) (q : Ideal (A ⧸ slice I a)) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) ∧
      q.height + ↑(ds.length + 1) = (q.comap (Ideal.Quotient.mk (slice I a))).height := by
  obtain ⟨fs,rfl,_,he,hr⟩ := hc
  have heq : Ideal.ofList (fs.map Prod.fst ++ [X a - 1]) = slice I a := by
    rw [Ideal.ofList_append, he, Ideal.ofList_singleton]; rfl
  have hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst ++ [X a - 1]) := by
    rw [weak_append, he, map_sub, map_one]
    exact ⟨hr.toIsWeaklyRegular,slice_regular (𝒜 := quotientGrading I) (Join.degree I a)⟩
  simpa only [List.length_append,List.length_singleton,List.length_map] using
    local_cm _ hreg _ heq q

end NcCubic.Paper.Split
