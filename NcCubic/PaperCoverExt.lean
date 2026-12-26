/- Top Ext on a complete intersection, computed by the dual Koszul resolution. -/
module

public import StacksFrontier.RingTheory.Koszul.DualExactness
public import StacksFrontier.RingTheory.Koszul.TorComparison.Resolution
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover.Adjunction
open CategoryTheory Koszul

variable {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R)

/-- The resolution being used in the calculation of Ext. -/
def resolution (h : IsKoszulRegular f) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.span (Set.range f))) where
  complex := seqComplex f
  π := augmentation f
  quasiIso := augmentation_quasiIso f h

abbrev DualTop (R : Type) [CommRing R] (n : ℕ) :=
  Module.Dual R (⋀[R]^n (Fin n → R))

/-- The last coboundaries, with the empty sequence treated separately. -/
def boundaries : {n : ℕ} → (Fin n → R) → Submodule R (DualTop R n)
  | 0, _ => ⊥
  | m+1, f => LinearMap.range (Koszul.d (seqDual f) m).dualMap

/-- All top cochains are cocycles since the Koszul resolution vanishes above n.
The cohomology therefore amounts to quotienting by the last coboundaries. -/
abbrev TopExt := DualTop R n ⧸ boundaries f

theorem above_top (h : IsKoszulRegular f) :
    Limits.IsZero ((resolution f h).complex.X (n+1)) :=
  seqComplex_isZero_of_lt f (n+1) (by omega)

theorem mem_boundaries_iff (φ : DualTop R n) :
    φ ∈ boundaries f ↔ ∀ x, φ x ∈ Ideal.span (Set.range f) := by
  cases n with
  | zero =>
    rw [boundaries, Submodule.mem_bot, Set.range_eq_empty, Ideal.span_empty]
    exact ⟨fun h x => by rw [h]; exact Ideal.zero_mem _, fun h => LinearMap.ext h⟩
  | succ m =>
    rw [boundaries, LinearMap.mem_range, mem_span_iff_exists_dual_d_eq]
    rfl

def value (R : Type) [CommRing R] (n : ℕ) : DualTop R n →ₗ[R] R where
  toFun φ := φ (topGen R n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value_surjective (R : Type) [CommRing R] (n : ℕ) :
    Function.Surjective (value R n) := by
  intro x
  refine ⟨x • (topEquiv R n).toLinearMap, ?_⟩
  change x * topEquiv R n (topGen R n) = x
  rw [topEquiv_topGen, mul_one]

variable (I : Ideal R) (he : Ideal.span (Set.range f) = I)

def valueMod : DualTop R n →ₗ[R] R ⧸ I := I.mkQ.comp (value R n)

include he in
theorem boundaries_eq_ker : boundaries f = LinearMap.ker (valueMod (n := n) I) := by
  ext φ
  rw [mem_boundaries_iff, he, LinearMap.mem_ker]
  change (∀ x, φ x ∈ I) ↔ Ideal.Quotient.mk I (φ (topGen R n)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h => h _,fun h x => ?_⟩
  rw [eq_smul_topGen x, map_smul]
  exact I.smul_mem _ h

/-- Evaluating a class of functionals at the top wedge induces the desired
ungraded isomorphism. -/
def coeffEquiv : TopExt f ≃ₗ[R] R ⧸ I :=
  (Submodule.quotEquivOfEq _ _ (boundaries_eq_ker f I he)).trans
    ((valueMod I).quotKerEquivOfSurjective (I.mkQ_surjective.comp (value_surjective R n)))

theorem coeffEquiv_mk (φ : DualTop R n) :
    coeffEquiv f I he (Submodule.Quotient.mk φ) = Ideal.Quotient.mk I (φ (topGen R n)) := by
  rfl

abbrev quotientAction : Module (R ⧸ I) (TopExt f) :=
  (coeffEquiv f I he).toAddEquiv.module (R ⧸ I)

def coeffEquivOver :
    let _ := quotientAction f I he
    TopExt f ≃ₗ[R ⧸ I] R ⧸ I :=
  (coeffEquiv f I he).toAddEquiv.linearEquiv (R ⧸ I)

/-- The transported action really is induced by the original action of R. -/
theorem quotientAction_mk (r : R) (x : TopExt f) :
    let _ := quotientAction f I he
    Ideal.Quotient.mk I r • x = r • x := by
  let _ := quotientAction f I he
  apply (coeffEquivOver f I he).injective
  rw [map_smul]
  exact ((coeffEquiv f I he).map_smul r x).symm

end NcCubic.Paper.CriticalCover.Adjunction
