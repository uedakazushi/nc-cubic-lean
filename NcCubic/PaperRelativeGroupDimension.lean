/- Krull dimension of the smooth connected group of weighted
coordinate changes. -/
module
public import NcCubic.PaperRelativeGroupSmooth
public import NcCubic.PaperRelativeGroupDomain
public import NcCubic.PaperRelativeDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open PrimeSpectrum TopologicalSpace MvPolynomial
variable {N : ℕ}

theorem dimension_away {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsDomain A] {a : A} (ha : a ≠ 0) :
    ringKrullDim A = ringKrullDim (Localization.Away a) := by
  have : IsDomain (Localization.Away a) := Localization.Away.isDomain ha
  let f := comap (algebraMap A (Localization.Away a))
  have he : Topology.IsOpenEmbedding f := localization_away_isOpenEmbedding _ a
  rw [← topologicalKrullDim_eq_ringKrullDim (Localization.Away a)]
  refine le_antisymm ?_ ?_
  · rw [he.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact Relative.dimension_open he.isOpen_range (Set.range_nonempty _)
  · rw [← topologicalKrullDim_eq_ringKrullDim A]
    exact he.isInducing.topologicalKrullDim_le

theorem slot_ne (a : Fin N) : slot (a,a) (a,a) ≠ 0 := by
  let f := (points N ℂ).symm (Point.change 1)
  have he : f (slot (a,a) (a,a)) = mixed (raw (1 : Family.Change N ℂ)) (a,a) (a,a) :=
    congrArg (fun p : Point N ℂ => mixed p.val (a,a) (a,a)) ((points N ℂ).apply_symm_apply (Point.change 1))
  intro hz
  rw [hz,map_zero,mixed_raw] at he
  simp [entry,direct] at he

theorem delta_ne (a : Fin N) : delta (a,a) (a,a) ≠ 0 := by
  let i : Entry N := (a,a)
  let g : Family.Change N ℂ := 1
  let f := aeval (R := ℂ) (encode i g)
  have hu : IsUnit (f (delta i i)) := by
    change IsUnit (f.toRingHom (denominator i i X))
    rw [denominator_map]
    have he : f.toRingHom ∘ X = encode i g := funext (aeval_X _)
    rw [he,encode_open i i g (by simp [i,g,entry,direct])]
    simp [i,g,mixed_raw,entry,direct]
  intro hz
  exact hu.ne_zero ((congrArg f hz).trans (map_zero _))

theorem dimension (hN : 0 < N) : ringKrullDim (RingOf N) = (N^2 : ℕ) := by
  have : Algebra.FiniteType ℂ (RingOf N) := finiteType N
  let a : Fin N := ⟨0,hN⟩
  rw [dimension_away (slot_ne a),ringKrullDim_eq_of_ringEquiv (chart (a,a) (a,a)).toRingEquiv,
    ← dimension_away (delta_ne a),MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field,zero_add,ENat.card_eq_coe_fintype_card]
  simp [Entry,pow_two]

end NcCubic.Paper.RelativeGroup
