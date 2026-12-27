/- Dual block components in affine coordinates. The empty index type
gives Spec ℂ, whereas an empty family of planes has empty union. -/
module
public import NcCubic.PaperBlocks
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public noncomputable section
namespace NcCubic.Paper.Blocks
open Module MvPolynomial PrimeSpectrum

variable {ι : Type*} [DecidableEq ι]

/-- The three coordinates on the s-th dual plane. -/
def project (s : ι) : Coord ι →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval fun u => if u.1 = s then X u.2 else 0

theorem project_surjective (s : ι) : Function.Surjective (project s) := by
  have eq : (project s).comp (rename (Prod.mk s)) = AlgHom.id _ _ := by
    ext i
    simp [project]
  intro p
  exact ⟨_, DFunLike.congr_fun eq p⟩

theorem plane_kernel (s : ι) : planeIdeal s = RingHom.ker (project s) := by
  have eq : (rename (Prod.mk s)).comp (project s) = axis s := by
    ext i
    obtain ⟨i,j⟩ := i
    by_cases h : i = s <;> simp [project, axis, h]
  rw [planeIdeal_eq_ker, ← eq]
  ext p
  simp only [RingHom.mem_ker, AlgHom.comp_apply]
  rw [map_eq_zero_iff _ (rename_injective _ (fun _ _ h => (Prod.mk.inj h).2))]

/-- Polynomial coordinates, including the images of all ambient variables. -/
theorem plane_coordinates (s : ι) :
    ∃ e : (Coord ι ⧸ planeIdeal s) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ,
      ∀ u : ι × Fin 3, e (Ideal.Quotient.mk _ (X u)) = if u.1 = s then X u.2 else 0 := by
  refine ⟨(Ideal.quotientEquivAlgOfEq ℂ (plane_kernel s)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (project_surjective s)), ?_⟩
  intro u
  change project s (X u) = _
  simp [project]

variable (I : Ideal (Coord ι))

/-- The ideal of a plane inside the affine contraction scheme. -/
def componentIdeal (s : ι) : Ideal (Coord ι ⧸ I) :=
  (planeIdeal s).map (Ideal.Quotient.mk I)

theorem component_coordinates (h : I = mixedIdeal ι) (s : ι) :
    ∃ e : ((Coord ι ⧸ I) ⧸ componentIdeal I s) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ,
      ∀ u : ι × Fin 3, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I (X u))) =
        if u.1 = s then X u.2 else 0 := by
  obtain ⟨a,ha⟩ := plane_coordinates s
  have hle : I ≤ planeIdeal s := h.le.trans (mixed_le_plane s)
  refine ⟨(DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ hle).trans a,?_⟩
  exact ha

theorem comap_component (h : I = mixedIdeal ι) (s : ι) :
    (componentIdeal I s).comap (Ideal.Quotient.mk I) = planeIdeal s := by
  rw [componentIdeal, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left]
  exact h.le.trans (mixed_le_plane s)

theorem minimal_components [Nonempty ι] (h : I = mixedIdeal ι) :
    minimalPrimes (Coord ι ⧸ I) = Set.range (componentIdeal I) := by
  apply Set.image_injective.mpr
    (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [← Ideal.minimalPrimes_eq_comap, ← Set.range_comp]
  have eq : Ideal.comap (Ideal.Quotient.mk I) ∘ componentIdeal I = planeIdeal :=
    funext (comap_component I h)
  rw [eq, h, minimal_mixed]

theorem components [Nonempty ι] (h : I = mixedIdeal ι) :
    ∃ e : ι ≃ irreducibleComponents (PrimeSpectrum (Coord ι ⧸ I)),
      ∀ s, (e s).val = zeroLocus (componentIdeal I s : Set (Coord ι ⧸ I)) := by
  have hp (s : ι) : (componentIdeal I s).IsPrime := by
    have hs : componentIdeal I s ∈ minimalPrimes (Coord ι ⧸ I) := by
      rw [minimal_components I h]
      exact ⟨s,rfl⟩
    exact hs.1.1
  have eq : irreducibleComponents (PrimeSpectrum (Coord ι ⧸ I)) =
      Set.range fun s => zeroLocus (componentIdeal I s : Set (Coord ι ⧸ I)) := by
    rw [← zeroLocus_minimalPrimes, minimal_components I h, ← Set.range_comp]
    rfl
  have hi : Function.Injective (fun s => zeroLocus (componentIdeal I s : Set (Coord ι ⧸ I))) := by
    intro s t he
    have ht := congrArg vanishingIdeal he
    simp only [vanishingIdeal_zeroLocus_eq_radical, (hp _).radical] at ht
    apply planeIdeal_injective
    rw [← comap_component I h s, ← comap_component I h t, ht]
  rw [eq]
  exact ⟨Equiv.ofInjective _ hi,fun _ => rfl⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Fintype ι] {A : ι → Submodule ℂ W}

/-- The scheme union formula (and even its set-theoretic version) holds
exactly for a nonempty family. Each component is the coordinate plane with
the indicated projection. With no blocks the scheme instead has one point,
with coordinate algebra ℂ. -/
theorem contraction_scheme (hA : DirectSum.IsInternal A)
    (Q : ∀ s, ⋀[ℂ]^3 (A s)) (hn : ∀ s, Q s ≠ 0)
    (b : ∀ s, Basis (Fin 3) ℂ (A s)) :
    let J := wedgeIdeal (collect hA b) (total Q)
    (J = ⨅ s, planeIdeal s ↔ Nonempty ι) ∧
    (zeroLocus (J : Set (Coord ι)) =
      ⋃ s : ι, zeroLocus (planeIdeal s : Set (Coord ι)) ↔ Nonempty ι) ∧
    (∀ s : ι, ∃ e : ((Coord ι ⧸ J) ⧸ componentIdeal J s) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ,
      ∀ u : ι × Fin 3, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk J (X u))) =
        if u.1 = s then X u.2 else 0) ∧
    (Nonempty ι → ∃ e : ι ≃ irreducibleComponents (PrimeSpectrum (Coord ι ⧸ J)),
      ∀ s, (e s).val = zeroLocus (componentIdeal J s : Set (Coord ι ⧸ J))) ∧
    (IsEmpty ι → Nonempty ((Coord ι ⧸ J) ≃ₐ[ℂ] ℂ) ∧
      ∃! _ : PrimeSpectrum (Coord ι ⧸ J), True) := by
  intro J
  have h : J = mixedIdeal ι := (schemeDescription hA Q hn b).1
  refine ⟨?_,?_,component_coordinates J h,fun _ => components J h,?_⟩
  · cases isEmpty_or_nonempty ι with
    | inl hi =>
      have he : J = ⊥ := wedge_empty _ _
      simpa [he, bot_ne_top] using hi
    | inr hi => exact iff_of_true (h.trans mixed_eq_iInf) hi
  · cases isEmpty_or_nonempty ι with
    | inl hi =>
      have he : J = ⊥ := wedge_empty _ _
      simpa [he] using hi
    | inr hi =>
      refine iff_of_true ?_ hi
      ext p
      rw [h, Set.mem_iUnion]
      exact ⟨plane_le_prime p.isPrime, fun ⟨s,hs⟩ =>
        (mixed_le_plane s).trans (show planeIdeal s ≤ p.asIdeal from hs)⟩
  · intro hi
    have he : J = ⊥ := wedge_empty _ _
    let e := (Ideal.quotientEquivAlgOfEq ℂ he).trans
      ((AlgEquiv.quotientBot ℂ _).trans (MvPolynomial.isEmptyAlgEquiv ℂ _))
    let u := (homeomorphOfRingEquiv e.toRingEquiv).toEquiv
    exact ⟨⟨e⟩, u.symm default, trivial, fun x _ =>
      u.injective (Subsingleton.elim _ _)⟩

end NcCubic.Paper.Blocks
