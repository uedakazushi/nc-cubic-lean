/- A model of the base change of a complex scheme to an arbitrary
test scheme. Relative automorphisms are determined by their action on
pairs of points over a common source. -/
module
public import NcCubic.PaperAutGroupPieces

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open SchemeOrbit (Base)
open scoped CategoryTheory.MonoidalCategory
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

structure Model (X T : Over Base) where
  total : Over Base
  image : total ⟶ X
  param : total ⟶ T
  cart : IsPullback image.left param.left X.hom T.hom

namespace Model
variable {X T S V W : Over Base} (P : Model X T)

def canonical (X T : Over Base) : Model X T where
  total := X ⊗ T
  image := fst X T
  param := snd X T
  cart := IsPullback.of_hasPullback _ _

abbrev group := Aut (Over.mk P.param.left)

def join (x : V ⟶ X) (v : V ⟶ T) : V ⟶ P.total :=
  Over.homMk (P.cart.lift x.left v.left ((Over.w x).trans (Over.w v).symm)) (by
    rw [← Over.w P.image,← Category.assoc,P.cart.lift_fst,Over.w])

@[reassoc] theorem join_image (x : V ⟶ X) (v : V ⟶ T) :
    P.join x v ≫ P.image = x := Over.OverMorphism.ext (P.cart.lift_fst _ _ _)

@[reassoc] theorem join_param (x : V ⟶ X) (v : V ⟶ T) :
    P.join x v ≫ P.param = v := Over.OverMorphism.ext (P.cart.lift_snd _ _ _)

theorem equal {f g : V ⟶ P.total}
    (hx : f ≫ P.image = g ≫ P.image) (hv : f ≫ P.param = g ≫ P.param) : f = g :=
  Over.OverMorphism.ext (P.cart.hom_ext (congrArg Over.Hom.left hx)
    (congrArg Over.Hom.left hv))

theorem join_self : P.join P.image P.param = 𝟙 _ :=
  P.equal ((P.join_image _ _).trans (Category.id_comp _).symm)
    ((P.join_param _ _).trans (Category.id_comp _).symm)

@[reassoc] theorem join_comp (f : W ⟶ V) (x : V ⟶ X) (v : V ⟶ T) :
    P.join (f ≫ x) (f ≫ v) = f ≫ P.join x v := by
  apply P.equal
  · rw [P.join_image,Category.assoc,P.join_image]
  · rw [P.join_param,Category.assoc,P.join_param]

def arrow (φ : P.group) : P.total ⟶ P.total :=
  Over.homMk φ.asIso.hom.left (by
    rw [← Over.w P.param,← Category.assoc]
    exact congrArg (· ≫ T.hom) (Over.w φ.asIso.hom))

@[reassoc] theorem arrow_param (φ : P.group) :
    P.arrow φ ≫ P.param = P.param := Over.OverMorphism.ext (Over.w φ.asIso.hom)

theorem arrow_one : P.arrow 1 = 𝟙 _ := Over.OverMorphism.ext rfl

theorem arrow_mul (φ ψ : P.group) : P.arrow (φ*ψ) = P.arrow ψ ≫ P.arrow φ :=
  Over.OverMorphism.ext rfl

def atPoint (φ : P.group) (x : V ⟶ X) (v : V ⟶ T) : V ⟶ X :=
  P.join x v ≫ P.arrow φ ≫ P.image

theorem atPoint_one (x : V ⟶ X) (v : V ⟶ T) : P.atPoint 1 x v = x := by
  rw [atPoint,arrow_one,Category.id_comp,join_image]

theorem atPoint_comp (f : W ⟶ V) (φ : P.group) (x : V ⟶ X) (v : V ⟶ T) :
    f ≫ P.atPoint φ x v = P.atPoint φ (f ≫ x) (f ≫ v) := by
  rw [atPoint,atPoint,join_comp,Category.assoc]

theorem join_point (φ : P.group) (x : V ⟶ X) (v : V ⟶ T) :
    P.join (P.atPoint φ x v) v = P.join x v ≫ P.arrow φ := by
  apply P.equal
  · rw [join_image,Category.assoc]; rfl
  · rw [join_param,Category.assoc,arrow_param,join_param]

theorem atPoint_mul (φ ψ : P.group) (x : V ⟶ X) (v : V ⟶ T) :
    P.atPoint (φ*ψ) x v = P.atPoint φ (P.atPoint ψ x v) v := by
  rw [atPoint,atPoint,arrow_mul,join_point,Category.assoc,Category.assoc]

theorem ext {φ ψ : P.group}
    (h : ∀ {V : Over Base} (x : V ⟶ X) (v : V ⟶ T), P.atPoint φ x v = P.atPoint ψ x v) :
    φ = ψ := by
  have h' := h P.image P.param
  rw [atPoint,atPoint,join_self,Category.id_comp,Category.id_comp] at h'
  apply Aut.ext
  apply Iso.ext
  have he := congrArg Over.Hom.left (P.equal h' ((P.arrow_param φ).trans (P.arrow_param ψ).symm))
  exact Over.OverMorphism.ext he

end Model
end NcCubic.Paper.SchemeAut
