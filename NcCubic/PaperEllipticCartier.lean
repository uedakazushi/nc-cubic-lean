/- Invertibility of the ideal of the Pfaffian in X. The local
generators are the actual normalized homogeneous equations G and H. -/
module

public import NcCubic.PaperEllipticMultiplicity
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory
open CriticalCover (GrIdeal embedding locus)
open Degeneracy (chart sections normalize)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g)

theorem cubic_prime : (cubic hg).toIdeal.IsPrime :=
  (Ideal.span_singleton_prime (prime hg).ne_zero).mpr (prime hg)

theorem coord_not (a : Coord) : X a ∉ (cubic hg).toIdeal := by
  change X a ∉ Ideal.span {equation g}
  rw [Ideal.mem_span_singleton]
  intro hd
  have he := totalDegree_le_of_dvd_of_isDomain hd (X_ne_zero _)
  rw [(degree hg).totalDegree (prime hg).ne_zero,totalDegree_X] at he
  omega

theorem cubic_integral : IsIntegral (locus (cubic hg)) := by
  have := cubic_prime hg
  exact Join.integral_of_relevant _ (Join.slot 0 0) (coord_not hg _)

theorem contains : (embedding (cubic hg)).ker ≤ (embedding (divisor hg)).ker := by
  apply sup_eq_right.mp
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,sup_eq_right,chart_image,chart_image]
  apply Ideal.map_mono
  rw [cubic_span hg 0]
  exact le_sup_left

def inclusion : locus (divisor hg) ⟶ locus (cubic hg) :=
  IsClosedImmersion.lift (embedding (cubic hg)) (embedding (divisor hg)) (contains hg)

theorem inclusion_comp : inclusion hg ≫ embedding (cubic hg) = embedding (divisor hg) :=
  IsClosedImmersion.lift_fac _ _ _

instance : IsClosedImmersion (inclusion hg) := by
  have : IsClosedImmersion (inclusion hg ≫ embedding (cubic hg)) := by
    rw [inclusion_comp]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (embedding (cubic hg))

def onX := (inclusion hg).ker

def slice (a : Coord) : (locus (cubic hg)).affineOpens :=
  ⟨(embedding (cubic hg)) ⁻¹ᵁ (chart a).1,(chart a).2.preimage _⟩

def restrictChart (a : Coord) : sections a →+* Γ(locus (cubic hg), (slice hg a).1) :=
  ((embedding (cubic hg)).app (chart a).1).hom

theorem ker_restrict (a : Coord) :
    RingHom.ker (restrictChart hg a) = (cubic hg).toIdeal.map (normalize a) := by
  rw [← chart_image,Scheme.Hom.ker_apply]
  rfl

def localEquation (a : Coord) (s : Fin 2) := restrictChart hg a (normalize a (term g s))

theorem principal (a : Coord) (s : Fin 2) :
    (onX hg).ideal (slice hg a) = Ideal.span {localEquation hg a s} := by
  have hs : Function.Surjective (restrictChart hg a) :=
    Scheme.Hom.app_surjective _ _ (chart a).2
  have hc : (embedding (divisor hg)).ker.ideal (chart a) =
      Ideal.comap (restrictChart hg a) ((onX hg).ideal (slice hg a)) := by
    rw [← inclusion_comp,Scheme.Hom.ker_comp,Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rfl
  rw [← Ideal.map_comap_of_surjective (restrictChart hg a) hs ((onX hg).ideal (slice hg a)),
    ← hc, chart_image,
    cubic_span hg s,Ideal.map_sup,Ideal.map_sup,← ker_restrict,
    (Ideal.map_eq_bot_iff_le_ker (restrictChart hg a)).mpr le_rfl, bot_sup_eq,
    Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  rfl

theorem equation_ne (a : Coord) (s : Fin 2) : localEquation hg a s ≠ 0 := by
  intro h
  have hm : normalize a (term g s) ∈ RingHom.ker (restrictChart hg a) := h
  rw [ker_restrict] at hm
  obtain ⟨l,hl⟩ := clear_power a _ (term_degree hg s) hm
  have ht := ((cubic_prime hg).mem_or_mem hl).resolve_left
    (fun hx => coord_not hg a ((cubic_prime hg).mem_of_pow_mem l hx))
  have := cubic_prime hg
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (isRegular_iff_mem_nonZeroDivisors.mp (regular_term hg s))
    (Ideal.Quotient.eq_zero_iff_mem.mpr ht)

theorem cartier : Stacks.Divisors.IsEffectiveCartierDivisor (onX hg) := by
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_mem_support
  intro x _
  obtain ⟨a,ha⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (embedding (cubic hg) x)
  have hx : x ∈ ((slice hg a) : Set (locus (cubic hg))) := ha
  refine ⟨slice hg a, localEquation hg a 0, hx, principal hg a 0, ?_⟩
  have := cubic_integral hg
  have : Nonempty (slice hg a).1 := ⟨x,hx⟩
  exact mem_nonZeroDivisors_of_ne_zero (equation_ne hg a 0)

end NcCubic.Paper.Split
