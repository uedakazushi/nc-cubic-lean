/- The orbit space of the finite étale presentation of the fixed
Poisson stack. -/
module
public import NcCubic.PaperFixedGroupoid
public import NcCubic.PaperFixedScheme
public import NcCubic.StackQuotientOrbit

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open AlgebraicGeometry CategoryTheory Family Topology
variable {N : ℕ} (F : Equation N ℂ) (hN : 0 < N)

abbrev presentation (hN : 0 < N) := SchemeOrbit.relation (Poisson F) (act F hN)
abbrev Orbit (hN : 0 < N) := StackQuotient.Orbit (presentation F hN)
abbrev underlying (hN : 0 < N) := SchemeOrbit.underlying (Poisson F) (act F hN)
abbrev proj (hN : 0 < N) : (Poisson F).left → Orbit F hN :=
  StackQuotient.proj (presentation F hN)

theorem etale_source : Etale (presentation F hN).source.left :=
  let := finite_group F hN
  SchemeOrbit.source_etale _ _

theorem finite_source : IsFinite (presentation F hN).source.left :=
  let := finite_group F hN
  SchemeOrbit.source_finite _ _

theorem finite_type : LocallyOfFiniteType (presentation F hN).objects.hom ∧
    QuasiCompact (presentation F hN).objects.hom := by
  have := affine F
  have := finite_presentation F
  change LocallyOfFiniteType (Poisson F).hom ∧ QuasiCompact (Poisson F).hom
  exact ⟨inferInstance,inferInstance⟩

theorem arrows_finite_type : LocallyOfFiniteType (presentation F hN).arrows.hom ∧
    QuasiCompact (presentation F hN).arrows.hom := by
  obtain ⟨hl,hq⟩ := finite_type F hN
  have := finite_source F hN
  rw [← Over.w (presentation F hN).source]
  exact ⟨inferInstance,inferInstance⟩

theorem proj_quotient : IsQuotientMap (proj F hN) := StackQuotient.quotient_proj _

theorem proj_eq (x y : (Poisson F).left) :
    proj F hN x = proj F hN y ↔ ∃ g, underlying F hN g x = y :=
  (StackQuotient.proj_eq _ _ _).trans (SchemeOrbit.arrows _ _ _ _)

theorem saturation : ComponentOrbit.Saturation (underlying F hN) (proj F hN) :=
  ComponentOrbit.saturation_of_fibres _ _ (proj_eq F hN)

def quotientComponents : irreducibleComponents (Orbit F hN) ≃
    Quotient (ComponentOrbit.orbit (underlying F hN)) :=
  have := noetherian F
  (ComponentOrbit.equiv _ _ (saturation F hN) (proj_quotient F hN)).symm

end NcCubic.Paper.ProjectiveAut
