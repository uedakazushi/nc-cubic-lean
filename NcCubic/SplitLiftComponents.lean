/- The components of the actual centre, indexed by the two equations. -/
module
public import NcCubic.SplitLiftUnion

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open AlgebraicGeometry
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
set_option maxHeartbeats 500000
variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

instance integral_curve (s : Fin 2) : IsIntegral (curve hg s) := (curve_dimension hg s).1

theorem nontrivial_curve (s : Fin 2) : Nontrivial (curve hg s) := by
  by_contra! h
  have : Subsingleton (curve hg s) := h
  have hd := topologicalKrullDim_zero_of_discreteTopology (curve hg s)
  rw [(curve_dimension hg s).2] at hd
  exact not_lt_of_ge hd zero_lt_one

instance inhabited_centre : Nonempty (I e hg).subscheme :=
  Nonempty.map (pt e hg 0) inferInstance

theorem pt_cont (s : Fin 2) : Continuous (pt e hg s) :=
  (homeo e hg).continuous.comp continuous_sigmaMk

theorem positive : Lifting.Positive (I e hg) := by
  intro y
  obtain ⟨⟨s,x⟩,rfl⟩ := (homeo e hg).surjective y
  have := nontrivial_curve hg s
  have hu : (connectedComponent x).Nontrivial := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.nontrivial_univ
  have hi : Function.Injective (pt e hg s) := (homeo e hg).injective.comp sigma_mk_injective
  exact (hu.image hi).mono ((pt_cont e hg s).image_connectedComponent_subset x)

def side : (I e hg).subscheme → Fin 2 := Sigma.fst ∘ (homeo e hg).symm

theorem side_cont : Continuous (side e hg) := by
  have h : Continuous (Sigma.fst : (Σ s, curve hg s) → Fin 2) :=
    continuous_sigma fun _ => continuous_const
  exact h.comp (homeo e hg).symm.continuous

theorem side_pt (s : Fin 2) (x : curve hg s) :
    (side_cont e hg).connectedComponentsLift (.mk (pt e hg s x)) = s := by
  change ((homeo e hg).symm (homeo e hg ⟨s,x⟩)).1 = s
  rw [Homeomorph.symm_apply_apply]

def index : ConnectedComponents (I e hg).subscheme ≃ Fin 2 := by
  apply Equiv.ofBijective (side_cont e hg).connectedComponentsLift
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    obtain ⟨⟨s,u⟩,rfl⟩ := (homeo e hg).surjective x
    obtain ⟨⟨t,v⟩,rfl⟩ := (homeo e hg).surjective y
    obtain rfl : s = t := (side_pt e hg s u).symm.trans (hab.trans (side_pt e hg t v))
    exact congrArg (pt_cont e hg s).connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk u) (ConnectedComponents.mk v))
  · intro s
    obtain ⟨x⟩ := (inferInstance : Nonempty (curve hg s))
    exact ⟨_,side_pt e hg s x⟩

theorem index_pt (s : Fin 2) (x : curve hg s) :
    index e hg (.mk (pt e hg s x)) = s := side_pt e hg s x

end NcCubic.Paper.SplitLift
