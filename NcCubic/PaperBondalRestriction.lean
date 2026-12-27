/- Formation of the degeneracy ideal commutes with restriction to a closed
subscheme carrying the restricted bracket. -/
module
public import NcCubic.PaperBondalPower

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open Geometry AlgebraicGeometry CategoryTheory
variable {X Y S T : Scheme} {g : X ⟶ S} {f : Y ⟶ T}
    (r : X ⟶ Y) [IsClosedImmersion r] (τ : AlgebraicBivector f) (π : AlgebraicBivector g)
    (he : ∀ (U : Y.Opens) (a b : Γ(Y,U)),
      (r.app U).hom ((algebraicBivectorBracket f τ).bracket U a b) =
        (algebraicBivectorBracket g π).bracket _ ((r.app U).hom a) ((r.app U).hom b))
    (j : ℕ)

include he

omit [IsClosedImmersion r] in
theorem power_pullback (U : Y.Opens) (v : Fin (j+1) × Bool → Γ(Y,U)) :
    (r.app U).hom (power τ j U v) =
      power π j (r ⁻¹ᵁ U) (fun i => (r.app U).hom (v i)) := by
  simp only [power, map_sum, map_zsmul, map_prod, he]

theorem power_base_change (U : Y.affineOpens) :
    (powerIdeal π j).ideal ⟨_, U.2.preimage r⟩ =
      ((powerIdeal τ j).ideal U).map (r.app U.1).hom := by
  rw [powerIdeal_ideal, powerIdeal_ideal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  ext x
  refine ⟨?_,?_⟩
  · rintro ⟨v,rfl⟩
    choose w hw using fun i => r.app_surjective U.1 U.2 (v i)
    exact ⟨w,(power_pullback r τ π he j U.1 w).trans (congrArg _ (funext hw))⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,(power_pullback r τ π he j U.1 v).symm⟩

theorem power_intersection :
    ((powerIdeal π j).subschemeι ≫ r).ker = r.ker ⊔ powerIdeal τ j := by
  apply Scheme.IdealSheafData.ext
  funext U
  let V : X.affineOpens := ⟨_,U.2.preimage r⟩
  have e : ((powerIdeal π j).subschemeι ≫ r).ker.ideal U =
      Ideal.comap (r.app U.1).hom ((powerIdeal π j).subschemeι.ker.ideal V) := by
    rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
    rfl
  change _ = r.ker.ideal U ⊔ (powerIdeal τ j).ideal U
  rw [e,Scheme.IdealSheafData.ker_subschemeι, power_base_change r τ π he j U,
    Ideal.comap_map_of_surjective' _ (r.app_surjective U.1 U.2), Scheme.Hom.ker_apply, sup_comm]

end NcCubic.Paper.Bondal
