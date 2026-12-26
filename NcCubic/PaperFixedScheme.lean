/- From the coordinate action to the action by scheme automorphisms
over Spec ℂ. -/
module
public import NcCubic.PaperFixedAction
public import NcCubic.PaperFixedCopies
public import NcCubic.PaperFamilyAffine
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family AlgebraicGeometry CategoryTheory
variable {N : ℕ} (F : Equation N ℂ) (hN : 0 < N)

abbrev Poisson : Over SchemeOrbit.Base := Over.mk (projection F.form)

theorem affine : IsAffineHom (Poisson F).hom := projection_affine F.form

theorem finite_presentation : LocallyOfFinitePresentation (Poisson F).hom :=
  projection_finite F.form

theorem noetherian : TopologicalSpace.NoetherianSpace (Poisson F).left := by
  have : IsNoetherianRing (ChartAlgebra F.form) := by infer_instance
  exact inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (ChartAlgebra F.form)))

def automorphism (p : group F) : Aut (Poisson F) :=
  .of <| Over.isoMk (Scheme.Spec.mapIso (action F p).toRingEquiv.toCommRingCatIso.op)
    (by
      change Spec.map (CommRingCat.ofHom (action F p).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartAlgebra F.form))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartAlgebra F.form)))
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (action F p).commutes)))

theorem automorphism_eq (p : group F) :
    (automorphism F p).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (action F p).toRingEquiv.toRingHom) := rfl

def act (hN : 0 < N) : group F →* Aut (Poisson F) where
  toFun := automorphism F
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    rw [automorphism_eq]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_id _)
    exact CommRingCat.hom_ext (RingHom.ext (action_one F hN))
  map_mul' p q := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    rw [Aut.mul_asIso,Iso.trans_hom,Over.comp_left,automorphism_eq,automorphism_eq,
      automorphism_eq,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (action_mul F hN p q)))

theorem act_apply (p : group F) (x : PrimeSpectrum (ChartAlgebra F.form)) :
    (act F hN p).asIso.hom.left x = PrimeSpectrum.comap (action F p).toRingEquiv.toRingHom x := rfl

end NcCubic.Paper.ProjectiveAut
