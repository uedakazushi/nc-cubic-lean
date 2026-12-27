/- The projectivized cubic and pair as actual points of the two
smooth projective parameter spaces over the complex numbers. -/
module
public import NcCubic.PaperRelativePGLNormalized
public import NcCubic.PaperRelativePGLStalk

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (hN : 0 < N) {T D : Over Base}

theorem baseClass_structure (F : Equation N (Global T)) :
    baseClass hN F ≫ structureMap N = T.hom := by
  apply test_local (S := T)
  intro D _ _ f
  rw [← Category.assoc,baseClass_natural,Over.w]
  obtain ⟨d,u,hu⟩ := normalized_exists hN (F.base (pull f).toRingHom)
  rw [baseClass_scale hN _ u,normalized_base hN d _ hu,
    Category.assoc,coeffIncl_structure,Over.w]

def baseInclude (N : ℕ) : Cubics N ⟶ Projective N :=
  RelativeScheme.inc (X := Projective N) (smoothProjective N)

abbrev pairInclude (N : ℕ) :=
  (Incidence.project (Incidence.jacobiIdeal N) ⁻¹ᵁ smoothProjective N).ι

instance (N : ℕ) : IsOpenImmersion (baseInclude N).left :=
  inferInstanceAs (IsOpenImmersion (smoothProjective N).ι)

theorem forget_inc (N : ℕ) :
    (forgetPairs N).left ≫ (baseInclude N).left =
      pairInclude N ≫ Incidence.project (Incidence.jacobiIdeal N) := morphismRestrict_ι _ _

def baseTarget (hN : 0 < N) (F : Equation N (Global T)) : T ⟶ Cubics N :=
  let b : T ⟶ Projective N := Over.homMk (baseClass hN F) (baseClass_structure hN F)
  ((through_iff (X := Projective N) (smoothProjective N) b).mpr (base_smooth hN F)).choose

theorem baseTarget_inc (F : Equation N (Global T)) :
    (baseTarget hN F).left ≫ (baseInclude N).left = baseClass hN F := by
  let b : T ⟶ Projective N := Over.homMk (baseClass hN F) (baseClass_structure hN F)
  exact congrArg Over.Hom.left ((through_iff (X := Projective N) (smoothProjective N) b).mpr
    (base_smooth hN F)).choose_spec

theorem pairClass_smooth (x : Framed N (Global T)) :
    Set.range (pairClass hN x) ⊆ Set.range (pairInclude N) := by
  rw [pairInclude,Scheme.Opens.range_ι]
  rintro _ ⟨t,rfl⟩
  change (pairClass hN x ≫ Incidence.project (Incidence.jacobiIdeal N)) t ∈ smoothProjective N
  rw [forget_class]
  exact base_smooth hN x.val.equation ⟨t,rfl⟩

def pairTarget (hN : 0 < N) (x : Framed N (Global T)) : T ⟶ Pairs N :=
  let p := IsOpenImmersion.lift (pairInclude N) (pairClass hN x) (pairClass_smooth hN x)
  Over.homMk p (by
    change p ≫ (forgetPairs N).left ≫ (baseInclude N).left ≫ structureMap N = _
    rw [← Category.assoc (forgetPairs N).left,forget_inc,← Category.assoc p,
      ← Category.assoc p,IsOpenImmersion.lift_fac,forget_class,baseClass_structure])

theorem pairTarget_inc (x : Framed N (Global T)) :
    (pairTarget hN x).left ≫ pairInclude N = pairClass hN x :=
  IsOpenImmersion.lift_fac _ _ _

theorem pairTarget_forget (x : Framed N (Global T)) :
    pairTarget hN x ≫ forgetPairs N = baseTarget hN x.val.equation := by
  apply Over.OverMorphism.ext
  rw [← cancel_mono (baseInclude N).left,Over.comp_left,Category.assoc,forget_inc,
    ← Category.assoc,pairTarget_inc,forget_class,baseTarget_inc]

theorem baseTarget_natural (F : Equation N (Global T)) (f : D ⟶ T) :
    f ≫ baseTarget hN F = baseTarget hN (F.base (pull f).toRingHom) := by
  apply Over.OverMorphism.ext
  rw [← cancel_mono (baseInclude N).left,Over.comp_left,Category.assoc,baseTarget_inc,
    baseTarget_inc,baseClass_natural]

theorem pairTarget_natural (x : Framed N (Global T)) (f : D ⟶ T) (y : Framed N (Global D))
    (he : y.val = x.val.base (pull f).toRingHom) :
    f ≫ pairTarget hN x = pairTarget hN y := by
  apply Over.OverMorphism.ext
  rw [← cancel_mono (pairInclude N),Over.comp_left,Category.assoc,pairTarget_inc,
    pairTarget_inc,pairClass_natural hN x f y he]

end NcCubic.Paper.RelativePGL
