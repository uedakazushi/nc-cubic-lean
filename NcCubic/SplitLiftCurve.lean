/- A smooth plane cubic and its closed immersion into the corresponding coordinate plane. -/
module
public import NcCubic.SplitLiftForms
public import NcCubic.PaperEllipticCI
public import NcCubic.PaperThreefoldCurve

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial CategoryTheory AlgebraicGeometry Geometry.CanonicalHypersurface
open Stacks.HomogeneousIdeal (quotientMk surjective_quotientMk)
open Lifting (P Xeq projection)
open Split (Forms Coord T)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g) (s : Fin 2)

abbrev planeIdeal := equationIdeal (g s) (Split.ternary_degree hg s)
abbrev curve := Geometry.CanonicalHypersurface.scheme (g s) (Split.ternary_degree hg s)

theorem curve_dimension : IsIntegral (curve hg s) ∧ topologicalKrullDim (curve hg s) = 1 := by
  have hp := Split.ternary_prime hg s
  have : (planeIdeal hg s).toIdeal.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hh : (planeIdeal hg s).toIdeal.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit
  have hl : (planeIdeal hg s).toIdeal.height < Nat.card (Fin 3) := by
    rw [hh,Nat.card_fin]
    decide
  have hd : ringKrullDim (T ⧸ (planeIdeal hg s).toIdeal) = ↑(1+1 : ℕ) := by
    apply Join.eq_nat_of_add_eq (m := 1)
    have he := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim
      ℂ T (planeIdeal hg s).toIdeal (show (planeIdeal hg s).toIdeal.height = ↑(1:ℕ) by simp [hh])
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial,Nat.card_fin] at he
    exact he
  have hv (i : Fin 3) : X i - 1 ∉ (planeIdeal hg s).toIdeal := by
    have hz : (planeIdeal hg s).toIdeal ≤ RingHom.ker (eval (0 : Fin 3 → ℂ)) := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker,← aeval_eq_eval]
      exact Join.origin_zero (by decide) (Split.ternary_degree hg s)
    intro h
    have he := RingHom.mem_ker.mp (hz h)
    simp at he
  exact ⟨Join.integral (planeIdeal hg s) hl,Join.proj_dimension (planeIdeal hg s) hd hv hl⟩

def select (i : Ind) : T :=
  Sum.elim (fun p : Fin 2 × Fin 3 => if p.1 = s then X p.2 else 0) Fin.elim0 (e.symm i)

def toPlane : homogeneousSubmodule Ind ℂ →+*ᵍ homogeneousSubmodule (Fin 3) ℂ where
  toRingHom := (aeval (select e s) (R := ℂ)).toRingHom
  map_mem := by
    intro n p hp
    have hg : ∀ i, (select e s i).IsHomogeneous 1 := by
      intro i
      obtain ⟨t,j,rfl⟩ := cases_xy e i
      simp only [select,xy,Equiv.symm_apply_apply,Sum.elim_inl]
      split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
    have hh := IsHomogeneous.aeval hp _ hg
    rw [one_mul] at hh
    exact hh

theorem toPlane_X (i : Ind) : toPlane e s (X i) = select e s i := aeval_X _ _
theorem toPlane_C (c : ℂ) : toPlane e s (C c) = C c := by
  change aeval (select e s) (C c) = _
  simp

theorem toPlane_extend (p : T) : toPlane e s (rename (xy e s) p) = p := by
  change aeval (select e s) _ = _
  rw [aeval_rename]
  simp [Function.comp_def,select,xy]

theorem other {s t : Fin 2} (h : s ≠ t) : toPlane e s (term e hg t).val = 0 := by
  change aeval (select e s) (rename (xy e t) (g t)) = 0
  rw [aeval_rename]
  simp only [Function.comp_def,select,xy,Equiv.symm_apply_apply,Sum.elim_inl,ite_eq_right h.symm]
  change aeval (0 : Fin 3 → T) (g t) = 0
  rw [aeval_zero]
  have hz : (g t).coeff 0 = 0 := (Split.ternary_degree hg t).coeff_eq_zero (by simp)
  simp [constantCoeff,hz]

def ellipticMap := (quotientMk (planeIdeal hg s)).comp (toPlane e s)

theorem onto : Function.Surjective (ellipticMap e hg s) := by
  intro b
  obtain ⟨p,rfl⟩ := surjective_quotientMk (planeIdeal hg s) b
  exact ⟨rename (xy e s) p, by rw [ellipticMap,GradedRingHom.comp_apply,toPlane_extend]⟩

def immersion : curve hg s ⟶ P 5 :=
  Proj.map (ellipticMap e hg s) (Proj.irrelevant_le_map_of_surjective _ (onto e hg s))

instance : IsClosedImmersion (immersion e hg s) :=
  Proj.isClosedImmersion_map_of_surjective _ (onto e hg s)

abbrev K := (immersion e hg s).ker

end NcCubic.Paper.SplitLift
