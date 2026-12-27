/- The coefficient of a chosen monomial is a regular coordinate
on the frame space. Every rescaling is available and frames are
uniquely determined by their representative. -/
module
public import NcCubic.PaperRelativePGLData

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}

def Framing.coefficient (D : Framing a p) (d : Coeff N)
    {T : Over Base} [IsAffine T.left] (x : T ⟶ U) : Global T :=
  coefficients (D.read T x).equation.form d

structure CoordinatesLaw (D : Framing a p) : Prop where
  natural : ∀ (d : Coeff N) (T R : Over Base) [IsAffine T.left] [IsAffine R.left]
    (f : R ⟶ T) (x : T ⟶ U), D.coefficient d (f ≫ x) = pull f (D.coefficient d x)
  unit : ∀ (d : Coeff N) (T : Over Base) [IsAffine T.left] (x : T ⟶ U),
    Set.range (x ≫ p).left ⊆ D.chart d → IsUnit (D.coefficient d x)
  injective : ∀ (T : Over Base) [IsAffine T.left], Function.Injective (D.read T)
  scale : ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ U) (u : (Global T)ˣ),
    ∃ y : T ⟶ U, D.read T y = (D.read T x).scale u

variable (hN : 0 < N)

theorem baseCoordinates : CoordinatesLaw (baseFraming hN) where
  natural d T R _ _ f x := by
    change coefficients (readBase hN (f ≫ x)).form d = _
    rw [readBase_natural,Equation.base,coefficients,MvPolynomial.coeff_map]
    rfl
  unit d T _ x h := by
    have hx := (base_chart (x ≫ baseMap hN) d).mp h
    unfold InBaseChart at hx
    rw [baseMap_apply,baseTarget_inc] at hx
    exact unit_of_chart hN _ d hx
  injective T _ := fun _ _ h =>
    (readBase_bijective hN T).injective (congrArg Representative.equation h)
  scale T _ x u := by
    obtain ⟨y,hy⟩ := (readBase_bijective hN T).surjective ((readBase hN x).scale u)
    exact ⟨y,Representative.ext hy (smul_zero _).symm⟩

theorem pairCoordinates : CoordinatesLaw (pairFraming hN) where
  natural d T R _ _ f x := by
    change coefficients (readPair hN (f ≫ x)).val.equation.form d = _
    rw [readPair_natural,Representative.base,Equation.base,coefficients,MvPolynomial.coeff_map]
    rfl
  unit d T _ x h := by
    have hx := (pair_chart (x ≫ pairMap hN) d).mp h
    unfold InPairChart InBaseChart at hx
    rw [pairMap_apply,pairTarget_forget,baseTarget_inc] at hx
    exact unit_of_chart hN _ d hx
  injective T _ := fun _ _ h => (readPair_bijective hN T).injective (Subtype.ext h)
  scale T _ x u := by
    obtain ⟨y,hy⟩ := (readPair_bijective hN T).surjective (rescale (readPair hN x) u)
    exact ⟨y,congrArg Subtype.val hy⟩

end NcCubic.Paper.RelativePGL
