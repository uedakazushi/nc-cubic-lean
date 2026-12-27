/- Finiteness of a represented map, and of the standard projection
once finiteness is local in the fppf topology. The pullback test
uses the scheme in the given site, so there is no change of base site. The proof of finite_represented
adapts the argument of AxiomMath/Stacks, Spaces/Decent/FiniteFieldValuedPoint.lean,
revision 5ed82d14634e8d9576bb844c7bd4e3da66d450e7, Apache License 2.0. -/
module
public import NcCubic.StackQuotientEtaleDM
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.IntegralFinite

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Charts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Stack
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}

abbrev finiteMaps (C : BigFppfSite.{0}) (S : Scheme.{0}) (hS : C.Contains S) :
    MorphismProperty (AlgebraicSpaces C S hS) :=
  fun _ _ m => Space.IsFinite C S hS m.hom

theorem finite_represented {U V : BigFppfOver C S hS} (j : U ⟶ V)
    (hj : IsFinite ((BigFppfOver.toScheme C S hS).map j)) :
    finiteMaps C S hS (map j) := by
  intro T hT p
  let v := yoneda.preimage p
  let F := BigFppfOver.toScheme C S hS
  have : IsAffine (F.obj T) := hT
  have hv : yoneda.map v = p := yoneda.map_preimage _
  have hp : IsPullback (pullback.fst v j) (pullback.snd v j) v j := IsPullback.of_hasPullback _ _
  have hf : IsFinite (F.map (pullback.fst v j)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (hp.map F).flip hj
  exact ⟨pullback v j,pullback.fst v j,yoneda.map (pullback.snd v j),
    isAffine_of_isAffineHom (F.map (pullback.fst v j)),hf,by
      rw [← hv]
      exact (hp.map yoneda).flip⟩

theorem finite_base_change :
    (finiteMaps C S hS).IsStableUnderBaseChange where
  of_isPullback h hm :=
    Space.isFinite_of_isPullback C S hS (AlgebraicSpaces.isPullback_hom _ _ _ h) hm

open Stacks.Groupoids
variable {G : GroupoidScheme S} (H : Suitable C G)
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver C S H.base)}
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.p)

theorem finite_of_source (hf : IsFinite G.source.left)
    (hl : (finiteMaps C S H.base).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0,0} C S H.base)) :
    RelativeProperty C S H.base (finiteMaps C S H.base) (atlas H e) := by
  have := finite_base_change (C := C) (hS := H.base)
  exact atlas_property H e (finiteMaps C S H.base) (finite_represented (Slice.source H) hf)

end NcCubic.Paper.StackQuotient.Charts
