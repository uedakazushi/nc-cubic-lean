/- The Jacobian algebra of a smooth ternary cubic is local of length eight.
It is the transverse factor in the singular scheme of the split divisor. -/
module
public import NcCubic.PaperEllipticForms
public import NcCubic.PaperCoverQuadrics

@[expose] public noncomputable section

namespace NcCubic.Paper.Split
open MvPolynomial CriticalCover

/-- The three transverse quadratic equations. -/
def gradientIdeal (f : T) : Ideal T :=
  Ideal.span (Set.range fun j => pderiv j f)

abbrev JacobianAlgebra (f : T) := T ⧸ gradientIdeal f

namespace JacobianAlgebra
variable {f : T} (hf : f.IsHomogeneous 3) (hi : HasIsolatedGradientZero f)

section
include hf hi

theorem quadrics :
    IsQuadraticFamily (Equiv.sumEmpty (Fin 3) Empty) (fun j => pderiv j f) :=
  ⟨fun _ => hf.pderiv, fun x _ h => hi x h⟩

theorem regular :
    RingTheory.Sequence.IsRegular T ((enumerate (Fin 3)).map (fun j => pderiv j f)) :=
  regular_quadrics _ _ (quadrics hf hi)

theorem radical :
    (gradientIdeal f).radical = vanishingIdeal ℂ ({0} : Set (Fin 3 → ℂ)) := by
  exact GradientSyzygy.cubic_gradient_radical f hf hi

end

/-- Comparison of the homogeneous pieces with the quotient by three
squares gives a vector space basis indexed by subsets of three elements. -/
def basis (hf : f.IsHomogeneous 3) (hi : HasIsolatedGradientZero f) :
    Module.Basis (Fin 3 → Fin 2) ℂ (JacobianAlgebra f) := by
  have he : gradientIdeal f =
      specialFiber (Equiv.sumEmpty (Fin 3) Empty) (fun j => pderiv j f) := by
    symm
    rw [specialFiber, gradientIdeal, sup_eq_left, Ideal.span_le, Set.range_subset_iff]
    exact fun e => e.elim
  let e := (Ideal.quotientEquivAlgOfEq ℂ he).toLinearEquiv.trans
    (specialFiberEquiv _ _ (quadrics hf hi))
  exact (FermatThickening.transverseBasis ℂ (Fin 3)).map e.symm

include hf hi

theorem dimension : Module.finrank ℂ (JacobianAlgebra f) = 8 := by
  rw [Module.finrank_eq_card_basis (basis hf hi)]
  decide

theorem at_origin {R : Type} [CommRing R] [IsReduced R] (φ : JacobianAlgebra f →+* R)
    (p : T) :
    φ (Ideal.Quotient.mk _ p) = φ (Ideal.Quotient.mk _ (C (constantCoeff p))) := by
  have h : p - C (constantCoeff p) ∈ (gradientIdeal f).radical := by
    rw [radical hf hi, mem_vanishingIdeal_singleton_iff]
    simp [aeval_zero]
  obtain ⟨n, hn⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn, map_zero]

theorem isLocal : IsLocalRing (JacobianAlgebra f) := by
  have h : gradientIdeal f ≤ RingHom.ker constantCoeff := by
    intro p hp
    have h' := Ideal.le_radical (I := gradientIdeal f) hp
    rw [radical hf hi, mem_vanishingIdeal_singleton_iff] at h'
    simpa [aeval_zero] using h'
  let ε : JacobianAlgebra f →+* ℂ :=
    Ideal.Quotient.lift _ constantCoeff fun _ hp => RingHom.mem_ker.mp (h hp)
  have hmax := RingHom.ker_isMaximal_of_surjective ε
    (fun c => ⟨Ideal.Quotient.mk _ (C c), by simp [ε]⟩)
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨_, hmax, fun I hI => (hmax.eq_of_le hI.ne_top ?_).symm⟩
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : constantCoeff p = 0 := hx
  let _ : I.IsMaximal := hI
  have hr := at_origin hf hi (R := JacobianAlgebra f ⧸ I) (Ideal.Quotient.mk I) p
  rw [← Ideal.Quotient.eq_zero_iff_mem, hr,
    hp, map_zero, map_zero, map_zero]

open IsLocalRing in
/-- The length as a module over the local algebra itself. -/
theorem length : Module.length (JacobianAlgebra f) (JacobianAlgebra f) = 8 := by
  let A := JacobianAlgebra f
  let := isLocal hf hi
  let := Module.Finite.of_basis (basis hf hi)
  have hsurj : Function.Surjective (algebraMap ℂ (ResidueField A)) := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨constantCoeff p, (at_origin hf hi (residue A) p).symm⟩
  have h := IsLocalRing.length_restrictScalars ℂ A A
  have hd : Module.length (ResidueField ℂ) (ResidueField A) = 1 := by
    rw [← Module.length_eq_of_surjective (M := ResidueField A)
      (show Function.Surjective (algebraMap ℂ (ResidueField ℂ)) from residue_surjective),
      Module.length_eq_of_surjective (M := ResidueField A) hsurj, Module.length_eq_one]
  rw [hd, mul_one] at h
  rw [← h, Module.length_eq_finrank, dimension hf hi]
  rfl

end JacobianAlgebra
end NcCubic.Paper.Split
