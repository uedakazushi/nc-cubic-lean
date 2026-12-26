/- Restrict a twist to the actual zero scheme of a nonzero section.
No choice of a presentation of the section on affine charts occurs here. -/
module
public import NcCubic.LiftingFirst
public import NcCubic.LiftingLocal

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Geometry
open Scheme.Modules HypersurfaceSection
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 650000

variable {X : Scheme.{0}} (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (F : Γ(M,⊤))

abbrev divisor := zeroScheme X M F

abbrev onDivisor : X.Modules :=
  (pushforward (divisor M F).subschemeι).obj ((Scheme.Modules.pullback (divisor M F).subschemeι).obj M)

abbrev restrictTo : M ⟶ onDivisor M F :=
  (pullbackPushforwardAdjunction (divisor M F).subschemeι).unit.app M

def multiply : X.unitModule ⟶ M := M.unitHomEquiv.symm (sectionOfTop M F)

omit [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] in
theorem multiply_app (U : X.Opens) (c : Γ(X,U)) :
    (multiply M F).app U c = c • M.presheaf.map (homOfLE le_top).op F := by
  have h := unitHomEquiv_symm_app_apply M (sectionOfTop M F) U c
  rw [sectionOfTop_eval_top] at h
  exact h

omit [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] in
theorem multiply_top (c : Γ(X,⊤)) : (multiply M F).app ⊤ c = c • F := by
  rw [multiply_app,show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
    M.presheaf.map_id]
  rfl

variable [IsIntegral X] (hn : F ≠ 0)

include hn in
theorem restriction_sequence : ∃ h : multiply M F ≫ restrictTo M F = 0,
    (ShortComplex.mk (multiply M F) (restrictTo M F) h).ShortExact := by
  let s := sectionOfTop M F
  have he : s.eval (op ⊤) = F := sectionOfTop_eval_top M F
  have hs := isRegularSection_of_eval_top_ne_zero M s (by rwa [he])
  have ht := shortExact_zeroScheme_of_isRegularSection X M s hs
  dsimp only at ht
  rw [he] at ht
  exact ht

include hn in
theorem local_zero (U : X.Opens) (s : Γ(M,U)) :
    (restrictTo M F).app U s = 0 ↔ ∃ c : Γ(X,U), c • M.presheaf.map (homOfLE le_top).op F = s := by
  obtain ⟨w,e⟩ := restriction_sequence M F hn
  have := e.mono_f
  have h := e.exact.map_of_mono_of_preservesKernel (Stacks.Cohomology.sectionsFunctor X U)
    e.mono_f (by infer_instance)
  have h' : (restrictTo M F).app U s = 0 ↔ ∃ c : Γ(X,U), (multiply M F).app U c = s :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h s
  simp only [multiply_app] at h'
  exact h'

include hn in
theorem global_surj (hz : IsZero (first X.unitModule)) :
    Function.Surjective ((restrictTo M F).app ⊤) := by
  obtain ⟨w,e⟩ := restriction_sequence M F hn
  have he := Stacks.Cohomology.SectionsEpi.epi_map_g_of_isZero_rightDerived_one (glob X) e hz
  exact (ModuleCat.epi_iff_surjective _).mp he

end NcCubic.Paper.Lifting
