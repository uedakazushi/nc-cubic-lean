/- The orbit presentation of the first-integral base identifies
exactly the closed points of its weighted Proj over ℂ. -/
module
public import NcCubic.PaperFibresTuple

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {k m : ℕ}

theorem extension (P : ProjectiveSpectrum (grading k m)) :
    ∃ (x : Values k m) (hx : x ≠ 0), P.asHomogeneousIdeal ≤ (ofTuple x hx).asHomogeneousIdeal := by
  have h := P.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le] at h
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨g,hg,hgP⟩ := IsConcreteLE.not_le_iff_exists.mp h
  let I := P.asHomogeneousIdeal.toIdeal
  have hn : g ∉ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    rw [vanishingIdeal_zeroLocus_eq_radical,P.isPrime.radical]
    exact hgP
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x,hx,hxg⟩ := hn
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hxg (by rw [aeval_eq_eval,zero_value hd (show g ∈ grading k m d from hg)])
  have hsub : I ≤ RingHom.ker (eval x) := by
    intro g hg
    have hw := mem_zeroLocus_iff.mp hx g hg
    rwa [aeval_eq_eval] at hw
  refine ⟨x,hx',?_⟩
  have hu := Ideal.homogeneousCore_mono (grading k m) hsub
  rwa [show I.homogeneousCore (grading k m) = P.asHomogeneousIdeal from
    HomogeneousIdeal.toIdeal_homogeneousCore_eq_self _] at hu

theorem closed_tuple (x : Values k m) (hx : x ≠ 0) : IsClosed {ofTuple x hx} := by
  apply (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mpr
  refine ⟨(ofTuple x hx).asHomogeneousIdeal,?_⟩
  ext P
  rw [Set.mem_singleton_iff,ProjectiveSpectrum.mem_zeroLocus]
  constructor
  · rintro rfl
    exact Set.Subset.rfl
  · intro he
    obtain ⟨y,hy,hp⟩ := extension P
    have he' : (ofTuple x hx).asHomogeneousIdeal ≤ P.asHomogeneousIdeal := he
    obtain ⟨a,ha,hea⟩ := orbit (he'.trans hp)
    rw [← eq_of_scale (hx := hx) ha hea] at hp
    exact ProjectiveSpectrum.ext (le_antisymm hp he')

def realization (k m : ℕ) : WeightedSpace k m → closedPoints (scheme k m) :=
  Quotient.lift (fun v => ⟨ofTuple v.val v.property,closed_tuple v.val v.property⟩)
    (fun _ _ h => Subtype.ext (ofTuple_eq.mpr (Quotient.sound h)))

theorem realization_point (x : Values k m) (hx : x ≠ 0) :
    (realization k m (point x hx)).val = ofTuple x hx := rfl

theorem realization_bijective (k m : ℕ) : Function.Bijective (realization k m) := by
  constructor
  · intro p q
    induction p using point_induction with
    | h x hx =>
      induction q using point_induction with
      | h y hy =>
        intro he
        exact ofTuple_eq.mp (congrArg Subtype.val he)
  · rintro ⟨P,hP⟩
    change IsClosed ({P} : Set (ProjectiveSpectrum (grading k m))) at hP
    obtain ⟨x,hx,hle⟩ := extension P
    obtain ⟨S,hS⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mp hP
    have hs : P ∈ ProjectiveSpectrum.zeroLocus (grading k m) S := hS ▸ Set.mem_singleton _
    have hz : ofTuple x hx ∈ ProjectiveSpectrum.zeroLocus (grading k m) S :=
      fun _ hg => hle (hs hg)
    rw [← hS] at hz
    exact ⟨point x hx,Subtype.ext hz⟩

def closedEquiv (k m : ℕ) : WeightedSpace k m ≃ closedPoints (scheme k m) :=
  Equiv.ofBijective (realization k m) (realization_bijective k m)

end NcCubic.Paper.Fibres.Weighted
