/- The multiplication of two sections can be checked after a common
decomposition into constant sections. -/
module
public import NcCubic.PaperAutGroupIso

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open SchemeOrbit (Base)
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} {S T Y : Over Base}

theorem comp_sectionOf (f : S ⟶ T) (g : G) : f ≫ sectionOf T g = sectionOf S g := by
  rw [sectionOf,sectionOf,← Category.assoc,toUnit_unique (f ≫ toUnit _) (toUnit _)]

theorem on_sections (m : T ⟶ SchemeOrbit.Constant G) {a b : T ⟶ Y}
    (h : ∀ {V : Over Base} (f : V ⟶ T) (g : G), f ≫ m = sectionOf V g → f ≫ a = f ≫ b) :
    a = b := by
  apply hom_ext_of_constantGroupSchemePoint m
  intro g
  apply h _ g
  rw [pullback.condition,sectionOf,toUnit_unique (pullback.snd _ _) (toUnit _)]

theorem on_pairs (m n : T ⟶ SchemeOrbit.Constant G) {a b : T ⟶ Y}
    (h : ∀ {V : Over Base} (f : V ⟶ T) (g k : G),
      f ≫ m = sectionOf V g → f ≫ n = sectionOf V k → f ≫ a = f ≫ b) :
    a = b := by
  apply on_sections m
  intro V f g hg
  apply on_sections (f ≫ n)
  intro W u k hk
  rw [← Category.assoc,← Category.assoc]
  apply h _ g k
  · rw [Category.assoc,hg,comp_sectionOf]
  · rwa [Category.assoc]

theorem sectionOf_mul [Group G] (T : Over Base) (g k : G) :
    sectionOf T g * sectionOf T k = sectionOf T (g*k) := by
  rw [sectionOf,sectionOf,← MonObj.comp_mul,Hom.mul_def,lift_constantGroupSchemePoint_mul]

end NcCubic.Paper.SchemeAut
