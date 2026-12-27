/- Affine test schemes detect morphisms over the complex base.
A compatible family of values on all affine tests glues uniquely. -/
module
public import NcCubic.PaperAutGroupAffine
public import Mathlib.AlgebraicGeometry.Gluing

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RelativeScheme
open SchemeOrbit (Base)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S T : Over Base}

theorem spec_ext {Y Z : Scheme.{0}} {f g : Y ⟶ Z}
    (h : ∀ (R : CommRingCat) (u : Spec R ⟶ Y), u ≫ f = u ≫ g) : f = g := by
  apply Y.affineOpenCover.openCover.hom_ext
  intro i
  exact h _ (Y.affineOpenCover.f i)

@[instance_reducible] def structureOf {R : CommRingCat} (u : Spec R ⟶ Base) : Algebra ℂ R :=
  (Spec.preimage u).hom.toAlgebra

theorem structureOf_eq {R : CommRingCat} (u : Spec R ⟶ Base) :
    let := structureOf u
    (affine R).hom = u := Spec.map_preimage u

def test {R : CommRingCat} (u : Spec R ⟶ T.left) :
    let := structureOf (u ≫ T.hom)
    affine R ⟶ T :=
  let := structureOf (u ≫ T.hom)
  Over.homMk u (structureOf_eq _).symm

theorem affine_ext {f g : S ⟶ T}
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ S), u ≫ f = u ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply spec_ext
  intro R u
  let := structureOf (u ≫ S.hom)
  exact congrArg Over.Hom.left (h R (test u))

structure AffineRule (S T : Over Base) where
  value : ∀ {A : Type} [CommRing A] [Algebra ℂ A], (affine A ⟶ S) → (affine A ⟶ T)
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A →ₐ[ℂ] B) (u : affine A ⟶ S), value (affineMap e ≫ u) = affineMap e ≫ value u

namespace AffineRule
variable (a : AffineRule S T) {A B : Type} [CommRing A] [CommRing B]
  [Algebra ℂ A] [Algebra ℂ B]

theorem comp (f : affine B ⟶ affine A) (u : affine A ⟶ S) :
    a.value (f ≫ u) = f ≫ a.value u := by
  have he : affineMap (affineHom B A f) = f := (affineHom B A).injective (affineHom_affineMap _)
  have h := a.natural (affineHom B A f) u
  rwa [he] at h

theorem agree (u : affine A ⟶ S) (v : affine B ⟶ S)
    {V : Scheme} (p : V ⟶ (affine A).left) (q : V ⟶ (affine B).left)
    (h : p ≫ u.left = q ≫ v.left) : p ≫ (a.value u).left = q ≫ (a.value v).left := by
  apply spec_ext
  intro R r
  let := structureOf (r ≫ p ≫ (affine A).hom)
  let i : affine R ⟶ affine A := Over.homMk (r ≫ p) (by
    rw [Category.assoc]; exact (structureOf_eq _).symm)
  let j : affine R ⟶ affine B := Over.homMk (r ≫ q) (by
    have he : p ≫ (affine A).hom = q ≫ (affine B).hom := by
      rw [← Over.w u,← Over.w v,← Category.assoc,h,Category.assoc]
    rw [Category.assoc,← he]
    exact (structureOf_eq _).symm)
  have hij : i ≫ u = j ≫ v := Over.OverMorphism.ext (by
    change (r ≫ p) ≫ u.left = (r ≫ q) ≫ v.left
    rw [Category.assoc,Category.assoc,h])
  rw [← Category.assoc,← Category.assoc]
  exact congrArg Over.Hom.left (show i ≫ a.value u = j ≫ a.value v by
    rw [← a.comp,← a.comp,hij])

theorem representable : ∃ m : S ⟶ T,
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ S), u ≫ m = a.value u := by
  let U := S.left.affineOpenCover
  let f (i : U.I₀) : Spec (U.X i) ⟶ T.left :=
    let := structureOf (U.f i ≫ S.hom)
    (a.value (test (U.f i))).left
  have hf (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ f i = pullback.snd (U.f i) (U.f j) ≫ f j := by
    let := structureOf (U.f i ≫ S.hom)
    let := structureOf (U.f j ≫ S.hom)
    exact a.agree (test (U.f i)) (test (U.f j)) _ _ pullback.condition
  let m := U.openCover.glueMorphisms f hf
  have hm (i : U.I₀) : U.f i ≫ m = f i := U.openCover.ι_glueMorphisms f hf i
  have hbase : m ≫ T.hom = S.hom := by
    apply U.openCover.hom_ext
    intro i
    change U.f i ≫ m ≫ T.hom = U.f i ≫ S.hom
    rw [← Category.assoc,hm]
    let := structureOf (U.f i ≫ S.hom)
    exact (Over.w (a.value (test (U.f i)))).trans (structureOf_eq _)
  refine ⟨Over.homMk m hbase,?_⟩
  intro A _ _ u
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (U.openCover.pullback₁ u.left)
  intro i
  change pullback.fst u.left (U.f i) ≫ u.left ≫ m =
    pullback.fst u.left (U.f i) ≫ (a.value u).left
  rw [← Category.assoc,pullback.condition,Category.assoc,hm]
  let := structureOf (U.f i ≫ S.hom)
  exact (a.agree u (test (U.f i)) _ _ pullback.condition).symm

end AffineRule
end NcCubic.Paper.SchemeAut
