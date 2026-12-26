/- A complex algebra as a filtered colimit and its spectrum as a
cofiltered limit. The colimit is checked on underlying types. -/
module
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Basic.Complex.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Limits
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
variable (A : Type) [CommRing A] [Algebra ℂ A]

abbrev Index := {B : Subalgebra ℂ A // B.FG}

instance : Nonempty (Index A) := ⟨⟨⊥,Subalgebra.fg_bot⟩⟩

instance : IsDirectedOrder (Index A) :=
  ⟨fun i j => ⟨⟨i.val ⊔ j.val,i.property.sup j.property⟩,
    show i.val ≤ i.val ⊔ j.val from le_sup_left,
    show j.val ≤ i.val ⊔ j.val from le_sup_right⟩⟩

abbrev rings : Index A ⥤ CommRingCat where
  obj i := CommRingCat.of i.val
  map f := ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev cocone : Cocone (rings A) where
  pt := CommRingCat.of A
  ι := { app i := ofHom i.val.val.toRingHom
         naturality _ _ _ := rfl }

def isColimit : IsColimit (cocone A) := by
  classical
  have : ReflectsColimit (rings A) (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    let i : Index A := ⟨Algebra.adjoin ℂ ({x} : Finset A),Subalgebra.fg_adjoin_finset _⟩
    have hx : x ∈ i.val := Algebra.subset_adjoin (by simp)
    exact ⟨i,⟨x,hx⟩,rfl⟩
  · intro i x y he
    exact ⟨i,𝟙 i,Subtype.ext he⟩

abbrev bases : (Index A)ᵒᵖ ⥤ Scheme := (rings A).op ⋙ Scheme.Spec

abbrev cone : Cone (bases A) := Scheme.Spec.mapCone (cocone A).op

def isLimit : IsLimit (cone A) := isLimitOfPreserves Scheme.Spec (isColimit A).op

end NcCubic.Paper.SchemeAut.Approximation
