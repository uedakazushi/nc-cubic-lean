/- The centre as the actual disjoint union of the two plane cubics. -/
module
public import NcCubic.SplitLiftMap

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Lifting (P projection aff base)
open Geometry.ProjectiveCoordinateDerivatives (coordinateOpen)
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
set_option maxHeartbeats 600000
variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

def incl : (∐ curve hg) ⟶ P 5 := Sigma.desc (immersion e hg)

instance : IsClosedImmersion (incl e hg) :=
  DegeneracySupport.closedImmersion_desc (immersion e hg) (disjoint e hg)

abbrev I := (incl e hg).ker

theorem centre_smooth : Smooth (projection (I e hg)) := by
  apply smooth_ker
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  apply IsZariskiLocalAtSource.of_openCover (sigmaOpenCover (curve hg))
  change ∀ s, Smooth (Sigma.ι (curve hg) s ≫ incl e hg ≫ base 5)
  intro s
  rw [incl,Sigma.ι_comp_desc_assoc]
  exact curve_smooth e hg s

theorem centre_iso : ∃ u : (∐ curve hg) ≅ (I e hg).subscheme,
    u.hom ≫ (I e hg).subschemeι = Sigma.desc (immersion e hg) :=
  Split.closed_iso (incl e hg) (I e hg) rfl

def homeo : (Σ s, curve hg s) ≃ₜ (I e hg).subscheme :=
  (sigmaMk (curve hg)).trans (centre_iso e hg).choose.hom.homeomorph

def pt (s : Fin 2) (x : curve hg s) := homeo e hg ⟨s,x⟩

theorem pt_immersion (s : Fin 2) (x : curve hg s) :
    (I e hg).subschemeι (pt e hg s x) = immersion e hg s x := by
  change (I e hg).subschemeι ((centre_iso e hg).choose.hom (sigmaMk (curve hg) ⟨s,x⟩)) = _
  rw [sigmaMk_mk,← Scheme.Hom.comp_apply,(centre_iso e hg).choose_spec,
    ← Scheme.Hom.comp_apply,Sigma.ι_comp_desc]

theorem I_open (s : Fin 2) (i : Fin 3) :
    (I e hg).ideal (aff (xy e s i)) = (K e hg s).ideal (aff (xy e s i)) := by
  have hu : I e hg = ⨅ t, K e hg t := by
    rw [I,← Scheme.Hom.iInf_ker_openCover_map_comp (incl e hg) (sigmaOpenCover (curve hg))]
    change (⨅ t, (Sigma.ι (curve hg) t ≫ Sigma.desc (immersion e hg)).ker) = _
    simp only [Sigma.ι_comp_desc,K]
  rw [hu,Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  refine le_antisymm (iInf_le _ s) (le_iInf fun t => ?_)
  by_cases h : s = t
  · rw [h]
  · intro a _
    rw [K,Scheme.Hom.ker_apply,RingHom.mem_ker]
    exact (Lifting.empty_ext
      (U := (immersion e hg t) ⁻¹ᵁ coordinateOpen (xy e s i))
      (fun ⟨x,hx⟩ => off e hg h i x hx) _ _)

end NcCubic.Paper.SplitLift
