/- Every geometric point of the stack of pairs has a simultaneous
representative for it and its image in the stack of cubics. The
identified automorphism groups of these representatives are related
by the stated closed immersion of finite étale group schemes. -/
module
public import NcCubic.PolarRelativePGLAutForget
public import NcCubic.PolarRelativeFieldObjects

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit RelativeScheme RelativePGL Geometric
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj

namespace Projective
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N} (s : Supports C hN)
    {K : Type} [Field K] [Algebra ℂ K] (hK : C.Contains (affine K).left)
    (x : affine K ⟶ Pairs N)
    (a : Descent.Model (quotientStack s.pair.realization))
    (c : Descent.Model (quotientStack s.cubic.realization))

local notation "T" => schemeSiteObject C s.pair.base (X := affine K) hK

def represented_forget :
    inModel (projectiveAction hN) s.cubic (cubicSite s hK x) c ≅
      (CategoryTheory.Functor.fiberFunctorOfCompEq (a.leg c s.forget).w (T)).obj
        (inModel (projectivePairAction hN) s.pair (pairSite s hK x) a) :=
  a.fibreLegIso c s.forget
    (Descent.comparisonIso (realize s.pair s.cubic (forgetProjective hN).hom) (T)
      (pairSite s hK x)) (Iso.refl _) (Iso.refl _)

variable [IsAlgClosed K]

theorem geometric_point_surjective (y : a.small.p.Fiber (T)) :
    ∃ x : affine K ⟶ Pairs N,
      Nonempty (inModel (projectivePairAction hN) s.pair (pairSite s hK x) a ≅ y) ∧
      Nonempty (inModel (projectiveAction hN) s.cubic (cubicSite s hK x) c ≅
        (CategoryTheory.Functor.fiberFunctorOfCompEq (a.leg c s.forget).w (T)).obj y) ∧
      RepresentsAut (projectivePairAction hN) s.pair (pairSite s hK x) a (pairGroup hN x) ∧
      RepresentsAut (projectiveAction hN) s.cubic (cubicSite s hK x) c (cubicGroup hN x) ∧
      StabilizerCompatibility s hK x a c ∧
      IsFinite (pairGroup hN x).hom ∧ Etale (pairGroup hN x).hom ∧
      IsFinite (cubicGroup hN x).hom ∧ Etale (cubicGroup hN x).hom ∧
      IsMonHom (stabilizerInclusion hN x) ∧ IsClosedImmersion (stabilizerInclusion hN x).left := by
  have e : (BigFppfOver.toScheme C Base s.pair.base).obj (T) ≅ Spec (.of K) := Iso.refl _
  obtain ⟨v,⟨i⟩⟩ := Descent.model_field_objects s.pair.realization e a y
  let z := (Space.siteToOver C s.pair.base).map v
  obtain ⟨hp,hc,ht⟩ := geometric_automorphisms s hK z a c
  exact ⟨z,⟨i⟩,⟨represented_forget s hK z a c ≪≫
      (CategoryTheory.Functor.fiberFunctorOfCompEq (a.leg c s.forget).w (T)).mapIso i⟩,hp,hc,
    stabilizer_compatibility s hK z a c,ht⟩

end Projective
end NcCubic.Paper.RelativeFibre
