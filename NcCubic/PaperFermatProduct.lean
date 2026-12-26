/- Product in affine schemes. For every test algebra the map to all
the factors is bijective, by explicit projections with exterior sum
as inverse. No reducedness assumption on the test algebra is made. -/
module

public import NcCubic.PaperFermatSum

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial

variable {N : ℕ} (ρ : Partition N) (B : Part ρ)
    {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

abbrev Cone := Param N ⧸ coneIdeal ρ
abbrev coneQuotient := Ideal.Quotient.mkₐ ℂ (coneIdeal ρ)

open Classical in
def keep : Param N →ₐ[ℂ] Param N :=
  aeval (fun s => if Inside ρ B (sorted s) then X s else 0)

theorem keep_in {s : JacobiEquations.Variables N} (hi : Inside ρ B (sorted s)) :
    keep ρ B (X s) = X s := by simp [keep,hi]

theorem keep_out {s : JacobiEquations.Variables N} (hi : ¬Inside ρ B (sorted s)) :
    keep ρ B (X s) = 0 := by simp [keep,hi]

theorem keep_map : (parametrization ρ).comp (keep ρ B) = grassmannMap ρ B := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply]
  by_cases hi : Inside ρ B (sorted s)
  · rw [keep_in ρ B hi,← u_sorted,parametrization,frames_in ρ _ hi,grassmann_in ρ B hi]
  · rw [keep_out ρ B hi,map_zero,← u_sorted]
    exact (show grassmannMap ρ B (u (sorted s)) = 0 from grassmann_out ρ B hi).symm

/-- Ring map for projection to a single Grassmann cone. -/
def projection : Grassmann ρ B →ₐ[ℂ] Cone ρ :=
  Ideal.Quotient.liftₐ (grassmannIdeal ρ B) ((coneQuotient ρ).comp (keep ρ B)) (by
    intro p hp
    change Ideal.Quotient.mk (coneIdeal ρ) (keep ρ B p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change parametrization ρ (keep ρ B p) = 0
    rw [← AlgHom.comp_apply, keep_map]
    exact hp)

theorem projection_mk (p : Param N) :
    projection ρ B (grassmannQuotient ρ B p) = coneQuotient ρ (keep ρ B p) := rfl

theorem grassmannQuotient_out {s : JacobiEquations.Variables N} (hi : ¬Inside ρ B (sorted s)) :
    grassmannQuotient ρ B (X s) = 0 := by
  rw [← u_sorted]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (grassmann_out ρ B hi)

/-- The morphism from the product by exterior addition. -/
def sumMap (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) : Cone ρ →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (coneIdeal ρ) (pointSum (fun B => (x B).comp (grassmannQuotient ρ B)))
    (fun _ hp => sum_le ρ x hp)

theorem sumMap_mk (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) (p : Param N) :
    sumMap ρ x (coneQuotient ρ p) = pointSum (fun B => (x B).comp (grassmannQuotient ρ B)) p :=
  rfl

theorem sumMap_in (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) {s : JacobiEquations.Variables N}
    (hi : Inside ρ B (sorted s)) :
    sumMap ρ x (coneQuotient ρ (X s)) = x B (grassmannQuotient ρ B (X s)) := by
  rw [sumMap_mk,pointSum_X,Finset.sum_eq_single B]
  · rfl
  · intro C _ hC
    have hc : ¬Inside ρ C (sorted s) := fun h => hC ((h 0).symm.trans (hi 0))
    rw [AlgHom.comp_apply,grassmannQuotient_out ρ C hc,map_zero]
  · simp

theorem sumMap_projection (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) :
    (sumMap ρ x).comp (projection ρ B) = x B := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  intro s
  change sumMap ρ x (projection ρ B (grassmannQuotient ρ B (X s))) =
    x B (grassmannQuotient ρ B (X s))
  rw [projection_mk]
  by_cases hi : Inside ρ B (sorted s)
  · rw [keep_in ρ B hi,sumMap_in ρ B x hi]
  · rw [keep_out ρ B hi,grassmannQuotient_out ρ B hi,map_zero,map_zero,map_zero]

theorem projection_sumMap (y : Cone ρ →ₐ[ℂ] R) :
    sumMap ρ (fun B => y.comp (projection ρ B)) = y := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  intro s
  change sumMap ρ _ (coneQuotient ρ (X s)) = y (coneQuotient ρ (X s))
  by_cases hi : ∃ B, Inside ρ B (sorted s)
  · obtain ⟨C,hC⟩ := hi
    rw [sumMap_in ρ C _ hC,AlgHom.comp_apply,projection_mk,keep_in ρ C hC]
  · have h0 : coneQuotient ρ (X s) = 0 := by
      rw [← u_sorted]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (u_mem ρ hi)
    rw [h0,map_zero,map_zero]

/-- The universal property of the product holds over every ℂ-algebra. -/
def productEquiv : (Cone ρ →ₐ[ℂ] R) ≃ (∀ B, Grassmann ρ B →ₐ[ℂ] R) where
  toFun y B := y.comp (projection ρ B)
  invFun := sumMap ρ
  left_inv := projection_sumMap ρ
  right_inv x := funext fun B => sumMap_projection ρ B x

theorem productEquiv_natural (g : R →ₐ[ℂ] S) (y : Cone ρ →ₐ[ℂ] R) :
    productEquiv ρ (g.comp y) = fun B => g.comp (productEquiv ρ y B) := rfl

end NcCubic.Paper.Fermat
