/- On any coefficient chart the equality relation on lifts of
Jacobi-compatible pairs is exactly the opposite scalar action. -/
module
public import NcCubic.PaperRelativePGLCommon
public import NcCubic.PaperRelativePGLPairLift

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
variable {N : ℕ} (hN : 0 < N) {T : Over Base}

def rescale {A : Type} [CommRing A] (x : Framed N A) (u : Aˣ) : Framed N A :=
  ⟨x.val.scale u, (ideal_zero_iff _).mp
    (by rw [scale_class]; exact (ideal_zero_iff _).mpr x.property)⟩

theorem pairTarget_eq [IsAffine T.left] (d : Coeff N) (x y : Framed N (Global T))
    (hx : InPairChart d (pairTarget hN x)) :
    pairTarget hN x = pairTarget hN y ↔ localClass x.val = localClass y.val := by
  constructor
  · intro h
    have he : pairClass hN x = pairClass hN y := by rw [← pairTarget_inc,h,pairTarget_inc]
    have hb : baseClass hN x.val.equation = baseClass hN y.val.equation := by
      rw [← forget_class,he,forget_class]
    unfold InPairChart at hx
    rw [pairTarget_forget] at hx
    obtain ⟨u,v,hu,hv⟩ := common hN d hx hb
    rw [pairClass_scale hN x (rescale x u) u rfl,pairClass_scale hN y (rescale y v) v rfl] at he
    have hxy := pair_unique hN d (x := rescale x u) (y := rescale y v) hu hv he
    rw [← scale_class x.val u,← scale_class y.val v]
    exact congrArg (fun z => localClass z.val) hxy
  · intro h
    obtain ⟨u,hu⟩ := (localClass_eq_iff _ _).mp h
    apply Over.OverMorphism.ext
    rw [← cancel_mono (pairInclude N),pairTarget_inc,pairTarget_inc,
      pairClass_scale hN x y u hu.symm]

end NcCubic.Paper.RelativePGL
