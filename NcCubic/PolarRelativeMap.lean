/- The product of two compatible maps of fibred groupoids. The site
has small homs and the two categories of sections can have large homs. -/
module
public import StacksFrontier.CategoryTheory.Sites.Stackification.TwoFibreProductGroupoid
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {X Y Z X' Y' Z' : BasedCategory.{1,1} C}

abbrev product (f : X ⥤ᵇ Y) (g : Z ⥤ᵇ Y) : BasedCategory.{1,1} C :=
  BasedCategory.ofFunctor (structureFunctor X.p Z.p Y.p f.toFunctor g.toFunctor)

def first (f : X ⥤ᵇ Y) (g : Z ⥤ᵇ Y) : product f g ⥤ᵇ X :=
  ⟨fst _ _ _ _ _,fst_comp_eq⟩

def second (f : X ⥤ᵇ Y) (g : Z ⥤ᵇ Y) : product f g ⥤ᵇ Z :=
  ⟨snd _ _ _ _ _,snd_comp_eq⟩

theorem fibred_product (f : X ⥤ᵇ Y) (g : Z ⥤ᵇ Y)
    (hx : X.p.IsFiberedInGroupoids) (hy : Y.p.IsFiberedInGroupoids)
    (hz : Z.p.IsFiberedInGroupoids) : (product f g).p.IsFiberedInGroupoids :=
  TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _ hx hz hy f.w g.w

variable {f : X ⥤ᵇ Y} {g : Z ⥤ᵇ Y} {f' : X' ⥤ᵇ Y'} {g' : Z' ⥤ᵇ Y'}
    {i : X ⥤ᵇ X'} {j : Y ⥤ᵇ Y'} {k : Z ⥤ᵇ Z'}
    (α : i.toFunctor ⋙ f'.toFunctor ≅ f.toFunctor ⋙ j.toFunctor)
    (hα : ∀ x, Y'.p.IsHomLift (𝟙 (X.p.obj x)) (α.hom.app x))
    (β : k.toFunctor ⋙ g'.toFunctor ≅ g.toFunctor ⋙ j.toFunctor)
    (hβ : ∀ z, Y'.p.IsHomLift (𝟙 (Z.p.obj z)) (β.hom.app z))

def cell :
    ((first f g).toFunctor ⋙ i.toFunctor) ⋙ f'.toFunctor ≅
      ((second f g).toFunctor ⋙ k.toFunctor) ⋙ g'.toFunctor :=
  isoWhiskerLeft (first f g).toFunctor α ≪≫
    isoWhiskerRight (psiIso X.p Z.p Y.p f.toFunctor g.toFunctor) j.toFunctor ≪≫
    isoWhiskerLeft (second f g).toFunctor β.symm

include hα hβ in
theorem cell_vertical (P : (product f g).obj) :
    Y'.p.IsHomLift (𝟙 ((product f g).p.obj P)) ((cell α β).hom.app P) := by
  have ha := hα P.x
  have hb := hβ P.y
  rw [P.hx] at ha
  rw [P.hy] at hb
  have hc := P.vertical
  have hd := isHomLift_map_of_comp_eq j.w (𝟙 P.base) P.iso.hom
  have he : Y'.p.IsHomLift (𝟙 P.base) (β.app P.y).inv := by
    have : Y'.p.IsHomLift (𝟙 P.base) (β.app P.y).hom := hb
    infer_instance
  exact isHomLift_id_comp Y'.p _ _ ha (isHomLift_id_comp Y'.p _ _ hd he)

def change : product f g ⥤ᵇ product f' g' where
  toFunctor := TwoFibreProductOver.lift X'.p Z'.p Y'.p f'.toFunctor g'.toFunctor
    (product f g).p ((first f g).toFunctor ⋙ i.toFunctor) ((second f g).toFunctor ⋙ k.toFunctor)
    (by rw [Functor.assoc,i.w,(first f g).w]) (by rw [Functor.assoc,k.w,(second f g).w])
    (cell α β) (cell_vertical α hα β hβ)
  w := lift_comp_structureFunctor _ _ _ _ _ _ _ _ _ _ _ _

theorem change_first :
    (change α hα β hβ).toFunctor ⋙ (first f' g').toFunctor =
      (first f g).toFunctor ⋙ i.toFunctor := rfl

theorem change_second :
    (change α hα β hβ).toFunctor ⋙ (second f' g').toFunctor =
      (second f g).toFunctor ⋙ k.toFunctor := rfl

end NcCubic.Paper.RelativeFibre.Descent
