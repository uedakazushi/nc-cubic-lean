/- Projective dimension of a homogeneous complete intersection. -/
module

public import NcCubic.PaperZeroCIDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open Stacks.HomogeneousIdeal (quotientGrading)
open CriticalCover (CompleteIntersection GrIdeal locus)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} [Fintype σ] {I : GrIdeal σ} {ds : List ℕ}

theorem ci_nonempty (hc : CompleteIntersection I ds)
    (hd : ds.length < Fintype.card σ) : Nonempty (locus I) := by
  classical
  obtain ⟨fs,rfl,_,he,hr⟩ := hc
  have hp := hr.top_ne_smul
  rw [smul_eq_mul, Ideal.mul_top, he] at hp
  obtain ⟨⟨P,hP⟩⟩ := Ideal.nonempty_minimalPrimes (Ne.symm hp)
  have hlt : P.height < Nat.card σ := by
    rw [← he,Ideal.ofList] at hP
    have hm := Ideal.height_le_ncard_of_mem_minimalPrimes_span (List.finite_toSet _) hP
    refine hm.trans_lt ?_
    rw [Nat.card_eq_fintype_card]
    rw [← List.coe_toFinset, Set.ncard_coe_finset]
    exact_mod_cast (List.toFinset_card_le _).trans_lt (by simpa using hd)
  let _ := hP.1.1
  obtain ⟨a,ha⟩ := Join.relevant P hlt
  let 𝒜 := homogeneousSubmodule σ ℂ
  let x : ProjectiveSpectrum 𝒜 := ⟨P.homogeneousCore 𝒜, hP.1.1.homogeneousCore, by
    intro hi
    exact ha ((Ideal.toIdeal_homogeneousCore_le 𝒜 P)
      (hi (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.one_pos (isHomogeneous_X ℂ a))))⟩
  have hle : I.toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
    exact I.isHomogeneous.toIdeal_homogeneousCore_eq_self ▸ Ideal.homogeneousCore_mono 𝒜 hP.1.2
  obtain ⟨y,_⟩ := (CriticalCover.mem_locus I x).mpr hle
  exact ⟨y⟩

def slice (I : GrIdeal σ) (a : σ) := I.toIdeal ⊔ Ideal.span {X a - 1}

/-- The coordinate ring of a standard chart as an explicit polynomial quotient. -/
def chartEquiv (I : GrIdeal σ) (a : σ) :
    Away (quotientGrading I) (Join.coordinate I a) ≃+* MvPolynomial σ ℂ ⧸ slice I a :=
  (DegreeOneChart.chartEquiv (quotientGrading I) (Join.degree I a)).trans
    ((Ideal.quotEquivOfEq (by
      rw [Ideal.map_span, Set.image_singleton,map_sub,map_one])).trans
        (DoubleQuot.quotQuotEquivQuotSup I.toIdeal (Ideal.span {X a - 1})))

theorem slice_dim_add (hc : CompleteIntersection I ds)
    (a : σ) (hp : slice I a ≠ ⊤) :
    ringKrullDim (MvPolynomial σ ℂ ⧸ slice I a) + ↑(ds.length + 1) = ↑(Fintype.card σ) := by
  obtain ⟨fs,rfl,_,he,hr⟩ := hc
  have heq : Ideal.ofList (fs.map Prod.fst ++ [X a - 1]) = slice I a := by
    rw [Ideal.ofList_append, he, Ideal.ofList_singleton]; rfl
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ ℂ)
      (fs.map Prod.fst ++ [X a - 1]) := by
    rw [weak_append, he, map_sub, map_one]
    exact ⟨hr.toIsWeaklyRegular,slice_regular (𝒜 := quotientGrading I) (Join.degree I a)⟩
  have hdim := dim_eq _ hreg (by rwa [heq])
  rw [heq, List.length_append,List.length_map,List.length_singleton] at hdim
  rw [List.length_map]
  exact hdim

theorem slice_dim (hc : CompleteIntersection I ds)
    {d : ℕ} (hd : Fintype.card σ = ds.length + d + 1) (a : σ)
    (hp : slice I a ≠ ⊤) : ringKrullDim (MvPolynomial σ ℂ ⧸ slice I a) = ↑d := by
  apply Join.eq_nat_of_add_eq (m := ds.length+1)
  exact (slice_dim_add hc a hp).trans (congrArg Nat.cast (by omega))

theorem chart_dim (hc : CompleteIntersection I ds)
    {d : ℕ} (hd : Fintype.card σ = ds.length + d + 1) (a : σ) (x : locus I)
    (hx : x ∈ Join.chart I a) :
    topologicalKrullDim ((Join.chart I a : Set (locus I))) = ↑d := by
  let e : (Join.chart I a : Set (locus I)) ≃ₜ PrimeSpectrum
      (Away (quotientGrading I) (Join.coordinate I a)) :=
    (Proj.basicOpenIsoSpec _ _ (Join.degree I a) Nat.one_pos).hom.homeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,(chartEquiv I a).ringKrullDim]
  exact slice_dim hc hd a (Ideal.Quotient.nontrivial_iff.mp
    (PrimeSpectrum.comap (chartEquiv I a).symm.toRingHom (e ⟨x,hx⟩)).nontrivial)

theorem ci_dim (hc : CompleteIntersection I ds)
    {d : ℕ} (hd : Fintype.card σ = ds.length + d + 1) :
    topologicalKrullDim (locus I) = ↑d := by
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_localKrullDim]
    refine iSup_le fun x => ?_
    obtain ⟨i,hi⟩ := Join.cover I x
    refine le_trans ?_ (chart_dim hc hd i x hi).le
    exact iInf_le_of_le (Join.chart I i : Set _)
      (iInf_le_of_le (Join.chart I i).2 (iInf_le _ hi))
  · obtain ⟨x⟩ := ci_nonempty hc (by omega)
    obtain ⟨i,hi⟩ := Join.cover I x
    exact (chart_dim hc hd i x hi).ge.trans
      (topologicalKrullDim_subspace_le (locus I) (Join.chart I i : Set _))

theorem ci_card (hc : CompleteIntersection I ds) (hn : Nonempty (locus I)) :
    ds.length < Fintype.card σ := by
  obtain ⟨x⟩ := hn
  obtain ⟨a,ha⟩ := Join.cover I x
  let e : (Join.chart I a : Set (locus I)) ≃ₜ PrimeSpectrum
      (Away (quotientGrading I) (Join.coordinate I a)) :=
    (Proj.basicOpenIsoSpec _ _ (Join.degree I a) Nat.one_pos).hom.homeomorph
  have hp := (PrimeSpectrum.comap (chartEquiv I a).symm.toRingHom (e ⟨x,ha⟩)).nontrivial
  have hdim := slice_dim_add hc a (Ideal.Quotient.nontrivial_iff.mp hp)
  have hle : ((ds.length + 1 : ℕ) : WithBot ℕ∞) ≤ ↑(Fintype.card σ) := by
    rw [← hdim]
    exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  exact_mod_cast hle

theorem ci_positive (hc : CompleteIntersection I ds)
    (hd : 0 < topologicalKrullDim (locus I)) : ds.length + 2 ≤ Fintype.card σ := by
  have hn : Nonempty (locus I) := by
    by_contra h
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).mpr (not_nonempty_iff.mp h)] at hd
    exact (not_lt_of_ge bot_le) hd
  have he := ci_card hc hn
  by_contra h
  rw [ci_dim hc (d := 0) (by omega),Nat.cast_zero] at hd
  exact (lt_irrefl _) hd

end NcCubic.Paper.ResidualZero
