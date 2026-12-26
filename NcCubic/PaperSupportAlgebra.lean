/- Evaluations on the central-coordinate zero locus, including tests over
rings with nilpotents and over arbitrary homogeneous prime quotients. -/
module

public import NcCubic.PaperSupportCombinatorics
public import NcCubic.PaperCover
public import NcCubic.PaperIdeal

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial Degeneracy CriticalCover
open BlockRank (Potentials Poly part)
open PlaneGradient (restrict total)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)
    {R : Type} [CommRing R] (φ : Poly k m →+* R)

def planeForm (f : Potentials k m) (s : Fin k) : Poly k m :=
  rename (fun i => .inl (s,i)) (restrict (f s))

include h in
theorem plane_degree (s : Fin k) : (planeForm f s).IsHomogeneous 3 := by
  obtain ⟨h₀,_⟩ := h.2 s
  exact h₀.rename_isHomogeneous

theorem plane_specialize (f : Potentials k m) (s : Fin k) (hu : CenterZero (coords φ)) :
    φ (part f s) = φ (planeForm f s) := by
  let ρ : BlockPoly m →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := aeval (Sum.elim X 0)
  let v : Fin 3 → BlockIndex k m := fun i => .inl (s,i)
  have he : φ.comp (rename (blockVariable s)).toRingHom =
      (φ.comp (rename v).toRingHom).comp ρ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [ρ]
    · rintro (i | j)
      · simp [ρ,blockVariable,v]
      · have hz : φ (X (.inr j)) = 0 := hu j
        simp [ρ,blockVariable,hz]
  exact DFunLike.congr_fun he (f s)

theorem vanish_block {d : ℕ} (g : BlockPoly m) (hg : g.IsHomogeneous d) (hd : 0 < d)
    (hu : CenterZero (coords φ)) (s : Fin k) (hs : OffBlock (coords φ) s) :
    φ (rename (blockVariable s) g) = 0 := by
  let ψ := φ.comp (rename (blockVariable s)).toRingHom
  have hi : Ideal.span (Set.range X) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le, Set.range_subset_iff]
    rintro (i | j)
    · change φ (rename (blockVariable s) (X (.inl i))) = 0
      rw [rename_X]
      exact hs i
    · change φ (rename (blockVariable s) (X (.inr j))) = 0
      rw [rename_X]
      exact hu j
  exact hi (Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hg)

include h

theorem critical_of_off (hu : CenterZero (coords φ)) (s : Fin k)
    (hs : OffBlock (coords φ) s) : Critical (values φ (total f)) s := by
  intro i
  change φ (allGrad f (s,i)) = 0
  rw [allGrad_eq]
  exact vanish_block φ _ (show (blockGrad (f s) i).IsHomogeneous 2 from (h.1 s).pderiv)
    (by decide) hu s hs

theorem off_of_critical [IsDomain R] (hu : CenterZero (coords φ)) (s : Fin k)
    (hs : Critical (values φ (total f)) s) : OffBlock (coords φ) s := by
  let ψ := φ.comp (rename (blockVariable s)).toRingHom
  have hp := RingHom.ker_isPrime ψ
  have hz : vanishingIdeal ℂ ({0} : Set (Fin 3 ⊕ Fin m → ℂ)) ≤ RingHom.ker ψ := by
    rw [← (parameters_of_quadrics _ _ (block_quadrics (h.1 s) (h.2 s))).radical,
      Ideal.ofList_append, ideal_enumerate, ideal_enumerate]
    refine (Ideal.radical_mono ?_).trans hp.radical.le
    rw [sup_le_iff, Ideal.span_le, Ideal.span_le, Set.range_subset_iff, Set.range_subset_iff]
    constructor
    · intro i
      change φ (rename (blockVariable s) (blockGrad (f s) i)) = 0
      rw [← allGrad_eq]
      exact hs i
    · intro j
      change φ (rename (blockVariable s) (X (.inr j))) = 0
      rw [rename_X]
      exact hu j
  intro i
  have hx : X (.inl i) ∈ RingHom.ker ψ :=
    hz (by rw [mem_vanishingIdeal_singleton_iff]; simp)
  change φ (rename (blockVariable s) (X (.inl i))) = 0 at hx
  rw [rename_X] at hx
  exact hx

theorem radial_on_center_zero (hu : CenterZero (coords φ)) (s : Fin k) :
    radial (values φ (total f)) (coords φ) s = 3 * φ (planeForm f s) := by
  rw [← map_radial, radial_euler h.1 (show total f = ∑ t, part f t from rfl),
    map_sub, map_sum, map_mul, map_ofNat, plane_specialize φ f s hu]
  have hz (j : Fin m) : φ (X (.inr j)) = 0 := hu j
  simp [hz]

theorem radial_iff (hu : CenterZero (coords φ)) (s : Fin k) :
    radial (values φ (total f)) (coords φ) s = 0 ↔ φ (planeForm f s) = 0 := by
  have hu' : IsUnit (3 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (3 : ℂ) ≠ 0 by norm_num)).map (φ.comp C)
  rw [radial_on_center_zero h φ hu s, hu'.mul_right_eq_zero]

theorem total_on_plane (s : Fin k) (hu : CenterZero (coords φ))
    (hx : ∀ t, t ≠ s → OffBlock (coords φ) t) : φ (total f) = φ (planeForm f s) := by
  rw [total, map_sum, Finset.sum_eq_single s]
  · exact plane_specialize φ f s hu
  · intro t _ ht
    exact vanish_block φ _ (h.1 t) (by decide) hu t (hx _ ht)
  · simp

end NcCubic.Paper.DegeneracySupport
