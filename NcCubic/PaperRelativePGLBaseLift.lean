/- Lifting arbitrary affine test points of the projective smooth
coefficient scheme to local generators. -/
module
public import NcCubic.PaperRelativePGLTargets
public import NcCubic.PaperRelativePGLInverse

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (hN : 0 < N) {T : Over Base} [IsAffine T.left] (d : Coeff N)

def InBaseChart (x : T ⟶ Cubics N) :=
  Set.range (x.left ≫ (baseInclude N).left) ⊆ (coeffOpen d : Set (projective N))

def InPairChart (x : T ⟶ Pairs N) := InBaseChart d (x ≫ forgetPairs N)

omit [IsAffine T.left] in
theorem coeffIncl_range : Set.range (coeffIncl d) = (coeffOpen d : Set (projective N)) := by
  rw [coeffIncl]
  change Set.range ((coeffOpen d).ι ∘ (coeffIso d).inv) = _
  rw [(coeffIso d).inv.surjective.range_comp,Scheme.Opens.range_ι]

theorem base_lift (x : T ⟶ Cubics N) (hx : InBaseChart d x) :
    ∃ F : Equation N (Global T), coefficients F.form d = 1 ∧ baseTarget hN F = x := by
  let g := x.left ≫ (baseInclude N).left
  have hr : Set.range g ⊆ Set.range (coeffIncl d) := by rw [coeffIncl_range]; exact hx
  let l := IsOpenImmersion.lift (coeffIncl d) g hr
  have he : l ≫ coeffIncl d = g := IsOpenImmersion.lift_fac _ _ _
  let L : T ⟶ affine (BaseRing d) := Over.homMk l (by
    rw [← coeffIncl_structure,← Category.assoc,he]
    exact Over.w (x ≫ baseInclude N))
  let f := hom (BaseRing d) T L
  have hs : Set.range (PrimeSpectrum.comap f.toRingHom) ⊆ chartOpen d := by
    rw [show Set.range (PrimeSpectrum.comap f.toRingHom) = Set.range L.left from
      (range_eq L).symm]
    change Set.range l ⊆ (smoothChart d : Set (Spec (.of (BaseRing d))))
    rw [← coeffIncl_smooth]
    rintro _ ⟨t,rfl⟩
    change (l ≫ coeffIncl d) t ∈ smoothProjective N
    rw [he]
    exact (x.left t).property
  let F := (openEquiv d (Global T)) ⟨f,hs⟩
  have hL : chartPoint d F.val = L :=
    (hom _ _).injective ((chartPoint_spec d F.val).trans (pointOf_chart d f))
  refine ⟨F.val,F.property,Over.OverMorphism.ext ?_⟩
  rw [← cancel_mono (baseInclude N).left,baseTarget_inc,normalized_base hN d _ F.property,hL]
  exact he

theorem base_unique {F G : Equation N (Global T)} (hf : coefficients F.form d = 1)
    (hg : coefficients G.form d = 1) (h : baseClass hN F = baseClass hN G) : F = G := by
  apply baseForm_injective
  exact Charts.normalized_unique (S := T.left) (coeffGrading N) (coeff_degree d) _ _ _ _
    ((baseForm_X F d).trans hf) ((baseForm_X G d).trans hg) h

end NcCubic.Paper.RelativePGL
