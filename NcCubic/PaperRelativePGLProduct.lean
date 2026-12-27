/- Affine test schemes suffice to recognize a product in the
category of schemes over the complex numbers. -/
module
public import NcCubic.PaperRelativePGLGluing

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit
variable {X Y Z : Over Base} (f : Z ⟶ X) (g : Z ⟶ Y)

theorem product_of_affine
    (h : ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ X) (y : T ⟶ Y),
      ∃! z : T ⟶ Z, z ≫ f = x ∧ z ≫ g = y) :
    IsPullback f.left g.left X.hom Y.hom := by
  have hu {T : Over Base} {u v : T ⟶ Z} (a : u ≫ f = v ≫ f) (b : u ≫ g = v ≫ g) :
      u = v := by
    apply test_ext
    intro D _ _ i
    apply (h D ((i ≫ u) ≫ f) ((i ≫ u) ≫ g)).unique ⟨rfl,rfl⟩
    exact ⟨by rw [Category.assoc,Category.assoc,a],by rw [Category.assoc,Category.assoc,b]⟩
  apply IsPullback.mk' ((Over.w f).trans (Over.w g).symm)
  · intro T u v a b
    have e : v ≫ Z.hom = u ≫ Z.hom := by
      rw [← Over.w f,← Category.assoc,← Category.assoc,a]
    let u' : Over.mk (u ≫ Z.hom) ⟶ Z := Over.homMk u rfl
    let v' : Over.mk (u ≫ Z.hom) ⟶ Z := Over.homMk v e
    exact congrArg Over.Hom.left (hu (u := u') (v := v') (Over.OverMorphism.ext a)
      (Over.OverMorphism.ext b))
  intro T x y e
  let R := Over.mk (x ≫ X.hom)
  let a : R ⟶ X := Over.homMk x rfl
  let b : R ⟶ Y := Over.homMk y e.symm
  have hv (D : Over Base) [IsAffine D.left] (i : D ⟶ R) := h D (i ≫ a) (i ≫ b)
  let z (D : Over Base) [IsAffine D.left] (i : D ⟶ R) := (hv D i).exists.choose
  have hz (D : Over Base) [IsAffine D.left] (i : D ⟶ R) :
      z D i ≫ f = i ≫ a ∧ z D i ≫ g = i ≫ b := (hv D i).exists.choose_spec
  have hn (D E : Over Base) [IsAffine D.left] [IsAffine E.left] (j : E ⟶ D) (i : D ⟶ R) :
      j ≫ z D i = z E (j ≫ i) := by
    apply (hv E (j ≫ i)).unique _ (hz E _)
    exact ⟨by rw [Category.assoc,(hz D i).1,Category.assoc],
      by rw [Category.assoc,(hz D i).2,Category.assoc]⟩
  obtain ⟨w,hw⟩ := of_affine z hn
  have hf : w ≫ f = a := test_ext (fun D _ _ i => by rw [← Category.assoc,hw,(hz D i).1])
  have hg : w ≫ g = b := test_ext (fun D _ _ i => by rw [← Category.assoc,hw,(hz D i).2])
  exact ⟨w.left,congrArg Over.Hom.left hf,congrArg Over.Hom.left hg⟩

end NcCubic.Paper.RelativePGL
