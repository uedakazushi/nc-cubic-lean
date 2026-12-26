/- The geometric generic point lifts to the parameter scheme by
transitivity. Two independent directions are specialized simultaneously
and translated into independent vector fields on the original scheme. -/
module
public import NcCubic.PaperHomogeneousIndependent
public import NcCubic.PaperHomogeneousSpread
public import NcCubic.PaperHomogeneousParameter

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous.Family
open AlgebraicGeometry CategoryTheory Geometry Infinitesimal VectorFields
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable {B : Type} [CommRing B] [Algebra ℂ B]
variable (F : Family g f)

theorem arc_motion (x : Point f ℂ) (s : Point g B) (v : B →ₐ[ℂ] DualNumber ℂ)
    (p : Point f ℂ) (hp : (F.orbit x s).map ((reduce ℂ).comp v) = p) :
    (F.motion (s.map v)).move p = (F.orbit x s).map v := by
  rw [← hp,← Point.map_map,F.orbit_map,F.orbit_map,F.motion_orbit]

theorem arc_value (x : Point f ℂ) (s : Point g B) (v : B →ₐ[ℂ] DualNumber ℂ)
    (p : Point f ℂ) (hp : (F.orbit x s).map ((reduce ℂ).comp v) = p)
    (U : X.affineOpens) (h : (F.orbit x s).In U.val) (hu : p.In U.val) (a : Γ(X,U.val)) :
    p.value U.val hu (VectorFields.act (F.motion (s.map v)).field U.val a) =
      (v ((F.orbit x s).value U.val h a)).snd := by
  refine ((F.motion (s.map v)).value_field p U hu a).trans ?_
  exact congrArg TrivSqZeroExt.snd
    ((Point.value_congr (F.arc_motion x s v p hp) U.val _ _ a).trans
      ((F.orbit x s).value_map v U.val h a))

theorem fields_of_arcs (x : Point f ℂ) (s : Point g B) (U : X.affineOpens)
    (h : (F.orbit x s).In U.val) (a b : Γ(X,U.val)) (ξ η : B →ₐ[ℂ] DualNumber ℂ)
    (h0 : (reduce ℂ).comp ξ = (reduce ℂ).comp η)
    (h1 : (ξ ((F.orbit x s).value U.val h a)).snd = 1)
    (h2 : (ξ ((F.orbit x s).value U.val h b)).snd = 0)
    (h3 : (η ((F.orbit x s).value U.val h a)).snd = 0)
    (h4 : (η ((F.orbit x s).value U.val h b)).snd = 1) :
    Independent (F.motion (s.map ξ)).field (F.motion (s.map η)).field := by
  let p := (F.orbit x s).map ((reduce ℂ).comp ξ)
  have hu : p.In U.val := h.map _
  have hp : (F.orbit x s).map ((reduce ℂ).comp η) = p := congrArg (F.orbit x s).map h0.symm
  refine ⟨U.val,a,b,fun he => ?_⟩
  have hz := congrArg (p.value U.val hu) he
  rw [det,map_sub,map_mul,map_mul,map_zero,
    F.arc_value x s ξ p rfl U h hu a,F.arc_value x s η p hp U h hu b,
    F.arc_value x s η p hp U h hu a,F.arc_value x s ξ p rfl U h hu b,
    h1,h2,h3,h4,one_mul,zero_mul,sub_zero] at hz
  exact one_ne_zero hz

theorem fields [IsIntegral X] [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (x : Point f ℂ) (ht : F.Transitive x) (hdim : 2 ≤ topologicalKrullDim X) :
    ∃ D E : Fields f, Independent D E := by
  obtain ⟨U,hU⟩ := x.affine_neighborhood
  let : Nonempty U.val :=
    ⟨⟨x.hom (Classical.arbitrary (PrimeSpectrum ℂ)),
      hU (TopologicalSpace.Opens.mem_top _)⟩⟩
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(X,U.val) := Point.finiteType f U
  obtain ⟨K,k,alg,hK,p,hp,hi⟩ := geometric_generic f U
  obtain ⟨B,r,a,fin,s,e,hs,he⟩ := parameter ht U.val p hp
  let v := (F.orbit x s).algValue U.val hs
  have hv (b : Γ(X,U.val)) : e (v b) = p.value U.val hp b :=
    ((F.orbit x s).value_map e U.val hs b).symm.trans (Point.value_congr he _ _ hp b)
  have hinj : Function.Injective (e.comp v) := by
    intro b c hbc
    exact hi ((hv b).symm.trans (hbc.trans (hv c)))
  obtain ⟨a,b,d,d',ha,hb,ha',hb'⟩ := independent (e.comp v) hinj
    (hdim.trans (Point.dimension_le f U))
  obtain ⟨ξ,η,h0,h1,h2,h3,h4⟩ := arcs e (v a) (v b) d d' ha hb ha' hb'
  exact ⟨_,_,F.fields_of_arcs x s U hs a b ξ η h0 h1 h2 h3 h4⟩

end NcCubic.Paper.Homogeneous.Family
