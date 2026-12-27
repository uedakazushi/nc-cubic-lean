/- A relative automorphism of a family is determined on every affine
test scheme, and a natural operation extends to every test scheme. -/
module
public import NcCubic.PaperAutModelMap
public import NcCubic.PaperAutDense

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Model
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory RelativeScheme
open SchemeOrbit (Base)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X S T V : Over Base} (P : Model X T)

theorem ext_affine {φ ψ : P.group}
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x : affine A ⟶ X) (t : affine A ⟶ T),
      P.atPoint φ x t = P.atPoint ψ x t) : φ = ψ := by
  apply P.ext
  intro V x t
  apply affine_ext
  intro A _ _ f
  rw [atPoint_comp,atPoint_comp]
  exact h A _ _


/-- An operation specified on all affine test schemes. -/
structure AffineOperation (X T : Over Base) where
  act : ∀ {A : Type} [CommRing A] [Algebra ℂ A],
    (affine A ⟶ X) → (affine A ⟶ T) → (affine A ⟶ X)
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A →ₐ[ℂ] B) (x : affine A ⟶ X) (t : affine A ⟶ T),
    affineMap e ≫ act x t = act (affineMap e ≫ x) (affineMap e ≫ t)

namespace AffineOperation
variable (a : AffineOperation X T)

def rule : AffineRule P.total X where
  value u := a.act (u ≫ P.image) (u ≫ P.param)
  natural e u := by rw [a.natural,Category.assoc,Category.assoc]

def extend : Operation X T where
  act x t := P.join x t ≫ (rule P a).representable.choose
  natural _ _ _ := by rw [join_comp,Category.assoc]

theorem extend_act {A : Type} [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T) : (extend P a).act x t = a.act x t := by
  change P.join x t ≫ (rule P a).representable.choose = _
  rw [(rule P a).representable.choose_spec]
  change a.act (P.join x t ≫ P.image) (P.join x t ≫ P.param) = _
  rw [join_image,join_param]

variable (b : AffineOperation X T)

theorem inverse (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T), b.act (a.act x t) t = x)
    (x : V ⟶ X) (t : V ⟶ T) : (extend P b).act ((extend P a).act x t) t = x := by
  apply affine_ext
  intro A _ _ f
  rw [(extend P b).natural,(extend P a).natural,extend_act,extend_act,h]

def relative (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T), b.act (a.act x t) t = x)
    (k : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T), a.act (b.act x t) t = x) : P.group :=
  P.induce (extend P a) (extend P b) (inverse P a b h) (inverse P b a k)

theorem relative_apply (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T), b.act (a.act x t) t = x)
    (k : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (x : affine A ⟶ X) (t : affine A ⟶ T), a.act (b.act x t) t = x)
    {A : Type} [CommRing A] [Algebra ℂ A] (x : affine A ⟶ X) (t : affine A ⟶ T) :
    P.atPoint (relative P a b h k) x t = a.act x t :=
  (P.atPoint_induce _ _ (inverse P a b h) (inverse P b a k) x t).trans (extend_act P a x t)

end AffineOperation
end NcCubic.Paper.SchemeAut.Model
