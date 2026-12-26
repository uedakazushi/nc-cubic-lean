/- The genuine connecting map for the right derived functors of Γ. -/
module
public import NcCubic.Geometry.ProjectiveCohomology
public import NcCubic.Geometry.HypersurfaceRestrictionSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.RightDerivedDelta
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 500000

abbrev glob (X : Scheme.{0}) := Stacks.Cohomology.sectionsFunctor X ⊤
variable {X : Scheme.{0}} {S : ShortComplex X.Modules} (e : S.ShortExact)

abbrev first (M : X.Modules) := ((glob X).rightDerived 1).obj M

def boundary : (glob X).obj S.X₃ ⟶ first S.X₁ :=
  (glob X).rightDerivedZeroIsoSelf.inv.app S.X₃ ≫ (horseshoe e).delta (glob X) 0

theorem boundary_exact : Function.Exact ((glob X).map S.g) (boundary e) := by
  let G := glob X
  let a := G.rightDerivedZeroIsoSelf.inv
  have ha (M : X.Modules) : Function.Bijective (a.app M) :=
    ConcreteCategory.bijective_of_isIso _
  have he : Function.Exact ((G.rightDerived 0).map S.g) ((horseshoe e).delta G 0) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (((horseshoe e).exact_composableArrows₅ G 0).exact 1)
  intro t
  change (horseshoe e).delta G 0 (a.app S.X₃ t) = 0 ↔ _
  rw [he]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨s,rfl⟩ := (ha _).surjective b
    refine ⟨s,(ha _).injective ?_⟩
    rw [← ConcreteCategory.comp_apply,a.naturality]
    exact hb
  · rintro ⟨s,rfl⟩
    refine ⟨a.app S.X₂ s,?_⟩
    rw [← ConcreteCategory.comp_apply,← a.naturality]
    rfl

theorem boundary_surj (hz : IsZero (first S.X₂)) : Function.Surjective (boundary e) := by
  have := (horseshoe e).epi_delta (glob X) 0 hz
  exact (ModuleCat.epi_iff_surjective _).mp (by unfold boundary; infer_instance)

end NcCubic.Paper.Lifting
