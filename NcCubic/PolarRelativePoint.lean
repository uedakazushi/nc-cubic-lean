/- A specified smooth equation defines a complex point, with its value
on every complex test scheme given by ordinary change of coefficients. -/
module
public import NcCubic.PaperRelativeSchemePresentation
public import NcCubic.PaperFixedQuotient

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

abbrev pt : Over Base := Over.mk (𝟙 Base)

def toPoint (T : Over Base) : T ⟶ pt := Over.homMk T.hom (Category.comp_id _)

theorem unique {T : Over Base} (f g : T ⟶ pt) : f = g :=
  Over.mkIdTerminal.hom_ext _ _

variable {N : ℕ} [NeZero N] (F : Equation N ℂ) (hN : 0 < N) {S T : Over Base}

def fixedCubic (A : Type) [CommRing A] [Algebra ℂ A] : Cubic N A :=
  ⟨(F.base (algebraMap ℂ A)).form, (F.base (algebraMap ℂ A)).homogeneous⟩

omit [NeZero N] in
theorem fixedCubic_base {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) : (fixedCubic F A).base f = fixedCubic F B := by
  apply Subtype.ext
  change MvPolynomial.map f.toRingHom (MvPolynomial.map (algebraMap ℂ A) F.form) =
    MvPolynomial.map (algebraMap ℂ B) F.form
  rw [MvPolynomial.map_map,show f.toRingHom.comp (algebraMap ℂ A) = algebraMap ℂ B from
    RingHom.ext f.commutes]

def constantCubic (T : Over Base) : T ⟶ CoeffSpace N :=
  (valueCubic N T).symm (fixedCubic F (Global T))

theorem value_constant (T : Over Base) :
    valueCubic N T (constantCubic F T) = fixedCubic F (Global T) :=
  (valueCubic N T).apply_symm_apply _

theorem constantCubic_comp (f : S ⟶ T) :
    f ≫ constantCubic F T = constantCubic F S := by
  apply (valueCubic N S).injective
  rw [value_constant,show valueCubic N S (f ≫ constantCubic F T) =
    (valueCubic N T (constantCubic F T)).base (pull f) from
    (cubics N).map_comp f _,value_constant,fixedCubic_base]

theorem point_exists :
    ∃ y : pt ⟶ BaseSpace hN, y ≫ baseInc hN = constantCubic F pt := by
  have : IsAffine pt.left := inferInstanceAs (IsAffine Base)
  apply (through_iff _ _).mpr
  rw [RelativeScheme.smooth_iff hN,value_constant]
  exact (F.base _).smooth

def point : pt ⟶ BaseSpace hN := (point_exists F hN).choose

theorem point_inc : point F hN ≫ baseInc hN = constantCubic F pt :=
  (point_exists F hN).choose_spec

theorem point_comp (f : T ⟶ pt) :
    (f ≫ point F hN) ≫ baseInc hN = constantCubic F T := by
  rw [Category.assoc,point_inc,constantCubic_comp]

end NcCubic.Paper.RelativeFibre
