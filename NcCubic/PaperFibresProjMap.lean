/- The rational formula is realized by a scheme morphism on
the open of definition of the graded ring map (Stacks, 01MY). -/
module
public import NcCubic.PaperFibresClosed
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompare.BaseMap

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare (mapHom_base_asHomogeneousIdeal)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
variable {k m K M : ℕ}

def sourcePoint (x : Space K M) (hx : x ≠ 0) : ambient K M where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (homogeneousSubmodule _ ℂ)
  isPrime := (RingHom.ker_isPrime (eval x)).homogeneousCore
  not_irrelevant_le h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    apply hi
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule _ ℂ)
      Nat.one_pos (show X i ∈ homogeneousSubmodule _ ℂ 1 from isHomogeneous_X _ i))
    exact (eval_X (f := x) i).symm.trans
      (Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) hm)

theorem mem_sourcePoint {x : Space K M} {hx : x ≠ 0} {d : ℕ} {g : Poly K M}
    (hg : g.IsHomogeneous d) :
    g ∈ (sourcePoint x hx).asHomogeneousIdeal ↔ eval x g = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ h⟩

variable (p : Base k m → Poly K M) (hp : Graded p)

def domain : (ambient K M).Opens := mapDomain _ _ (gradedMap p hp)
def integralMap : (domain p hp).toScheme ⟶ scheme k m := mapHom _ _ (gradedMap p hp)

theorem domain_iff (x : Space K M) (hx : x ≠ 0) :
    sourcePoint x hx ∈ domain p hp ↔ values p x ≠ 0 := by
  rw [domain,mem_mapDomain_iff]
  constructor
  · rintro ⟨d,g,hd,hg,hg'⟩ hz
    apply hg'
    have he : (gradedMap p hp g).IsHomogeneous d := substitute hp hg
    rw [mem_sourcePoint he,gradedMap_eval,hz,zero_value hd hg]
  · intro hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨weight i,X i,weight_pos _,isWeightedHomogeneous_X _ _ _,?_⟩
    change aeval p (X i) ∉ _
    rw [aeval_X,mem_sourcePoint (hp i)]
    exact hi

theorem on_sourcePoint (x : Space K M) (hx : x ≠ 0) (hv : values p x ≠ 0) :
    integralMap p hp ⟨sourcePoint x hx,(domain_iff p hp x hx).mpr hv⟩ =
      ofTuple (values p x) hv := by
  apply ProjectiveSpectrum.ext
  refine (mapHom_base_asHomogeneousIdeal _ _ (gradedMap p hp)
    ⟨sourcePoint x hx,(domain_iff p hp x hx).mpr hv⟩).trans ?_
  apply HomogeneousIdeal.ext'
  intro d g hg
  change gradedMap p hp g ∈ (sourcePoint x hx).asHomogeneousIdeal ↔ _
  have he : (gradedMap p hp g).IsHomogeneous d := substitute hp hg
  rw [mem_sourcePoint he,gradedMap_eval,mem_tuple hg]

theorem represents (x : Space K M) (hx : x ≠ 0) (z : WeightedSpace k m) :
    projectiveMap p hp (Projectivization.mk ℂ x hx) = some z ↔
      ∃ h : sourcePoint x hx ∈ domain p hp,
        integralMap p hp ⟨sourcePoint x hx,h⟩ = (closedEquiv k m z).val := by
  rw [projectiveMap_mk]
  by_cases hv : values p x = 0
  · rw [hv,partialPoint_zero]
    exact iff_of_false (by simp) (fun ⟨h,_⟩ => (domain_iff p hp x hx).mp h hv)
  rw [partialPoint_of_ne hv,Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨(domain_iff p hp x hx).mpr hv,on_sourcePoint p hp x hx hv⟩
  · rintro ⟨h,he⟩
    apply (closedEquiv k m).injective
    exact Subtype.ext ((on_sourcePoint p hp x hx hv).symm.trans he)

end NcCubic.Paper.Fibres.Weighted
