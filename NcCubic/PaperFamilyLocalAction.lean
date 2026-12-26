/- The projective action on the nonreduced functor of points.
In a chosen standard chart both the equation and the exterior tensor
are normalized, and a change of chart has a unique such expression. -/
module
public import NcCubic.PaperFamilyPoints
public import NcCubic.PaperFamilyJacobiScheme

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations

namespace LocalSolutions
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

instance projectiveAction : MulAction (PGLN N A) (LocalSolutions N A) where
  smul g x := ⟨g • x.val,(LocalTotal.ideal_action g x.val).trans x.property⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def base (f : A →+* B) (x : LocalSolutions N A) : LocalSolutions N B :=
  ⟨LocalTotal.base f x.val,by rw [LocalTotal.ideal_base,x.property,Ideal.map_bot]⟩

theorem action_base (f : A →+* B) (g : PGLN N A) (x : LocalSolutions N A) :
    base f (g • x) = Matrix.ProjGenLinGroup.map f g • base f x :=
  Subtype.ext (LocalTotal.action_base f g x.val)

end LocalSolutions
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

abbrev ChartPoint (d : Coeff N) (A : Type) [CommRing A] [Algebra ℂ A] :=
  Σ x : OpenPoint d A, affineValues d A x

namespace ChartPoint
variable {d e : Coeff N} (x : ChartPoint d A)

def rep : Representative N A :=
  ⟨(openEquiv d A x.1).val,(atPointEquiv d A x.1 x.2).val⟩

def point : LocalSolutions N A := (chartPoints d A x).val

theorem point_eq : x.point.val = LocalTotal.localClass x.rep := rfl

theorem normalized : coefficients x.rep.equation.form d = 1 := (openEquiv d A x.1).property

theorem poisson (hN : 5 ≤ N) : (x.rep.equation.bivector x.rep.tensor).Poisson :=
  (x.rep.equation.bivector_poisson_iff hN _).mpr (atPointEquiv d A x.1 x.2).property

theorem point_injective : Function.Injective (point (d := d) (A := A)) :=
  fun _ _ h => (chartPoints d A).injective (Subtype.ext h)

theorem action_iff (y : ChartPoint e A) (g : GLN N A) :
    Matrix.ProjGenLinGroup.mk g • x.point = y.point ↔
      ∃ u : Aˣ, (x.rep.change g).scale u = y.rep := by
  rw [Subtype.ext_iff]
  exact LocalTotal.localClass_eq_iff (x.rep.change g) y.rep

theorem reframe (e : Coeff N) (g : PGLN N A) (h : standard e (g • x.point).val) :
    ∃! y : ChartPoint e A, g • x.point = y.point := by
  let y : ChartPoint e A := (chartPoints e A).symm ⟨g • x.point,h⟩
  have he : g • x.point = y.point := (congrArg Subtype.val
    ((chartPoints e A).apply_symm_apply ⟨g • x.point,h⟩)).symm
  exact ⟨y,he,fun z hz => point_injective (hz.symm.trans he)⟩

end ChartPoint
end NcCubic.Paper.Family
