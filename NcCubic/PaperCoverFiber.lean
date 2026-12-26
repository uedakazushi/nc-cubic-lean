/- Δ is the scheme fibre product of all K_s over the central projective space. -/
module

public import NcCubic.PaperCoverAmalgam
public import NcCubic.PaperCoverCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.HomogeneousIdeal (quotientGrading)
open Stacks.SymmetricAway (X_mem_homogeneousSubmodule_one)
open BlockRank (Potentials Poly)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

abbrev blockRing (s : Fin k) := BlockPoly m ⧸ (blockIdeal h s).toIdeal
abbrev deltaRing := Poly k m ⧸ (deltaIdeal h).toIdeal

theorem ring_amalgam :
    RingAmalgam (fun s => (blockMap h s : MvPolynomial (Fin m) ℂ →+* blockRing h s))
      (deltaMap h : MvPolynomial (Fin m) ℂ →+* deltaRing h)
      (fun s => (restrictionMap h s : blockRing h s →+* deltaRing h)) := by
  intro A _ a b hb
  let c := fun s => (b s).comp (Ideal.Quotient.mk (blockIdeal h s).toIdeal)
  obtain ⟨F,⟨hFa,hFc⟩,huniq⟩ := polynomial_amalgam k m a c hb
  have hF : ∀ x ∈ (deltaIdeal h).toIdeal, F x = 0 := by
    change (deltaIdeal h).toIdeal ≤ RingHom.ker F
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨s,i⟩,rfl⟩
    change F (allGrad f (s,i)) = 0
    rw [allGrad_eq]
    have he := DFunLike.congr_fun (hFc s) (blockGrad (f s) i)
    have hz : blockGrad (f s) i ∈ (blockIdeal h s).toIdeal := Ideal.subset_span ⟨i,rfl⟩
    exact he.trans (by unfold c
                       rw [RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero])
  let l := Ideal.Quotient.lift (deltaIdeal h).toIdeal F hF
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · exact hFa
  · intro s
    exact Ideal.Quotient.ringHom_ext (hFc s)
  · rintro w ⟨hwa,hwb⟩
    apply Ideal.Quotient.ringHom_ext
    apply huniq
    exact ⟨hwa, fun s => congrArg (fun t => t.comp (Ideal.Quotient.mk (blockIdeal h s).toIdeal))
      (hwb s)⟩

def blockProjection (s : Fin k) : locus (blockIdeal h s) ⟶ space (Fin m) :=
  projection Sum.inr (blockIdeal h s) (block_cover h s).no_base

def deltaProjection : locus (deltaIdeal h) ⟶ space (Fin m) :=
  projection Sum.inr (deltaIdeal h) (delta_cover h).no_base

def blockRestriction (s : Fin k) : locus (deltaIdeal h) ⟶ locus (blockIdeal h s) :=
  projMap (restrictionMap h s) (restriction_domain h s)

theorem blockRestriction_comp (s : Fin k) :
    blockRestriction h s ≫ blockProjection h s = deltaProjection h :=
  projMap_comp (blockMap h s) (deltaMap h) (restrictionMap h s) _ _ _
    (restriction_comp h s) X X_mem_homogeneousSubmodule_one
    (Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top ℂ (Fin m))

def criticalCone : WidePullbackCone (blockProjection h) :=
  WidePullbackCone.mk (deltaProjection h) (blockRestriction h) (blockRestriction_comp h)

def criticalLimit : IsLimit (criticalCone h) :=
  projMap_limit (blockMap h) (deltaMap h) (restrictionMap h)
    (fun s => (block_cover h s).no_base.domain) (delta_cover h).no_base.domain
    (restriction_domain h) (restriction_comp h) (ring_amalgam h)
    X X_mem_homogeneousSubmodule_one (Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top ℂ (Fin m))

end NcCubic.Paper.CriticalCover
