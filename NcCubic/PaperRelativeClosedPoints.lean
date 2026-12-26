/- Closed points and the locally closed support rank conditions. -/
module
public import NcCubic.PaperRelativeContractions
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open Family JacobiEquations
attribute [local instance] coeffFintype
variable {N k : ℕ} {F : CubicPolynomial N} {P : Exterior N ℂ}

theorem finiteType (N : ℕ) : Algebra.FiniteType ℂ (Ambient N) :=
  Algebra.FiniteType.trans (R := ℂ) (S := CoefficientRing N) (A := Ambient N)
    inferInstance inferInstance

theorem closed_point {x : Space N} (hx : x ∈ closedPoints (Space N)) :
    ∃ F : CubicPolynomial N, ∃ P : Exterior N ℂ, F.IsHomogeneous 3 ∧ point F P = x := by
  have hm : x.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  have hi : (Ideal.comap (flat N) x.asIdeal).IsMaximal := inferInstance
  obtain ⟨a,ha⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hi
  let f := (MvPolynomial.aeval a).comp (flat N).symm.toAlgHom
  obtain ⟨F,P,hF,he⟩ := evaluate_surjective f
  refine ⟨F,P,hF,PrimeSpectrum.ext ?_⟩
  ext p
  obtain ⟨p,rfl⟩ := (flat N).surjective p
  change evaluate F P (flat N p) = 0 ↔ p ∈ Ideal.comap (flat N) x.asIdeal
  rw [he,ha]
  simp [f]

theorem point_closed : point F P ∈ closedPoints (Space N) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact RingHom.ker_isMaximal_of_surjective (evaluate F P).toRingHom
    (fun c => ⟨algebraMap ℂ _ c,(evaluate F P).commutes c⟩)

theorem locallyClosed_total (hN : 0 < N) : IsLocallyClosed (total N) :=
  (smooth_open hN).isLocallyClosed.inter (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed

theorem locallyClosed_stratum (hN : 0 < N) (k : ℕ) : IsLocallyClosed (stratum N k) :=
  (locallyClosed_total hN).inter ((rank_closed _ _).isLocallyClosed.inter
    ((rank_closed _ _).isOpen_compl.isLocallyClosed))

theorem closed_suffices {S Z : Set (Space N)} (hS : IsLocallyClosed S) (hZ : IsClosed Z)
    (h : ∀ (F : CubicPolynomial N) (P : Exterior N ℂ), F.IsHomogeneous 3 →
      point F P ∈ S → point F P ∈ Z) : S ⊆ Z := by
  have hsub : S ∩ closedPoints (Space N) ⊆ Z := by
    rintro x ⟨hx,hc⟩
    obtain ⟨F,P,hF,rfl⟩ := closed_point hc
    exact h F P hF hx
  apply subset_closure.trans
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hS]
  exact hZ.closure_subset_iff.mpr hsub

theorem zero_rank (d : ℕ) : point F 0 ∈ rankLE N d := by
  rw [point_rankLE]
  intro a b c
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  rw [Matrix.of_apply,map_zero,HessianCompatibility.contraction_eval]
  rfl

theorem point_normal {k m : ℕ} (hF : F.IsHomogeneous 3) (he : N = 3*k + m)
    (hx : point F P ∈ stratum N k) :
    ∃ b : Frame N k m, HasBlockTrivector (exteriorTrivectorEquiv N P) b := by
  have hn : P ≠ 0 := fun h => hx.2.2 (h ▸ zero_rank _)
  obtain ⟨hs,hp⟩ := (point_total P hF).mp hx.1
  obtain ⟨l,d,hl,hd,b,hb⟩ := exists_normal hF hs hp hn
  have hlk := (point_stratum hl hb hx.1 k).mp hx
  subst l
  have : d = m := by omega
  subst d
  exact ⟨b,hb⟩

end NcCubic.Paper.Relative
