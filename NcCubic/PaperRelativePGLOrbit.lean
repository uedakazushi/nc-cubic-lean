/- A fully faithful map with an open surjective object morphism
induces a homeomorphism of orbit spaces. The proof uses actual scheme
points over fibre products, including non-rational points. -/
module
public import NcCubic.PaperRelativePGLCartesian
public import NcCubic.PaperRelativePGLFinite
public import NcCubic.PolarRelativeFullStack
public import NcCubic.StackQuotientChart

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
open Stacks.Groupoids StackQuotient

theorem compatible_points {U V W : Over Base} (f : U ⟶ W) (g : V ⟶ W)
    {x : U.left} {y : V.left} (h : f.left x = g.left y) :
    ∃ T : Over Base, ∃ u : T ⟶ U, ∃ v : T ⟶ V, ∃ t : T.left,
      u ≫ f = v ≫ g ∧ u.left t = x ∧ v.left t = y := by
  have s : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget Base)
  obtain ⟨t,ht,ht'⟩ := Scheme.exists_preimage_of_isPullback s x y h
  exact ⟨_,_,_,t,pullback.condition,ht,ht'⟩

theorem full_chart {G H : GroupoidScheme Base} (f : G.Hom H)
    (hf : RelativeFibre.FullyFaithful f) (hs : Smooth H.source.left)
    (ho : IsOpenMap f.mapObjects.left) (he : Function.Surjective f.mapObjects.left) :
    StackQuotient.Chart G (proj H ∘ f.mapObjects.left) := by
  refine ⟨(continuous_proj H).comp f.mapObjects.left.continuous,(open_proj H hs).comp ho,
    (surjective_proj H).comp he,?_⟩
  intro x y
  rw [Function.comp_apply,Function.comp_apply,proj_eq]
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨T,u,r,t,h,hu,hr⟩ := compatible_points f.mapObjects H.source hx.symm
    have ht : (r ≫ H.target).left t = f.mapObjects.left y := by
      rw [Over.comp_left,Scheme.Hom.comp_apply,hr,hy]
    obtain ⟨D,i,v,d,h',hi,hv⟩ := compatible_points (r ≫ H.target) f.mapObjects ht
    obtain ⟨a,⟨-,ha,hb⟩,-⟩ := RelativeFibre.unique_arrows hf (i ≫ u) v (i ≫ r)
      (by rw [Category.assoc,← h,Category.assoc]) (by rw [Category.assoc,h'])
    refine ⟨a.left d,?_,?_⟩
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,ha,Over.comp_left,Scheme.Hom.comp_apply,hi,hu]
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,hb,hv]
  · rintro ⟨z,rfl,rfl⟩
    refine ⟨f.mapArrows.left z,?_,?_⟩
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,f.map_source,
        Over.comp_left,Scheme.Hom.comp_apply]
    · rw [← Scheme.Hom.comp_apply,← Over.comp_left,f.map_target,
        Over.comp_left,Scheme.Hom.comp_apply]

namespace Framing
variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
  (D : Framing a p) (c : CoordinatesLaw D)
include c

theorem orbit_chart : StackQuotient.Chart a.groupoid (proj D.action.groupoid ∘ p.left) := by
  have := D.smooth c
  have := SmoothOfRelativeDimension.smooth 1 p.left
  have := D.geometric c
  have := source_dimension (NeZero.pos N) D.action
  exact full_chart D.comparison.hom D.fullyFaithful
    (SmoothOfRelativeDimension.smooth (N^2-1) _) p.left.isOpenMap p.left.surjective

def orbits (c : CoordinatesLaw D) : Orbit a.groupoid ≃ₜ Orbit D.action.groupoid :=
  (D.orbit_chart c).homeo

theorem orbits_proj (x : U.left) :
    D.orbits c (proj a.groupoid x) = proj D.action.groupoid (p.left x) := rfl

end Framing
end NcCubic.Paper.RelativePGL
