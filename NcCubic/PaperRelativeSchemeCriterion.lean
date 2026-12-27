/- A slice-category form of the square-zero criterion for a scheme
morphism to be formally unramified. -/
module
public import NcCubic.PaperRelativeSchemeRange
public import NcCubic.PaperFixedTaylor
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit ProjectiveAut
variable {X Y : Over Base}

theorem spec_squareZero {R S : CommRingCat.{0}} (φ : R ⟶ S)
    (h : RingHom.ker φ.hom ^ 2 = ⊥) :
    SquareZero (Spec.map φ).appTop.hom := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hs (a : Γ(Spec R, ⊤)) (ha : (Spec.map φ).appTop.hom a = 0) :
      e a ∈ RingHom.ker φ.hom := by
    have ht := congrArg (fun q : Γ(Spec R, ⊤) ⟶ S => q.hom a) (Scheme.ΓSpecIso_naturality φ)
    change (Scheme.ΓSpecIso S).hom.hom ((Spec.map φ).appTop.hom a) = φ.hom (e a) at ht
    rw [ha,map_zero] at ht
    exact ht.symm
  intro a b ha hb
  apply e.injective
  rw [map_mul,map_zero]
  have he := Ideal.mul_mem_mul (hs a ha) (hs b hb)
  rw [← pow_two,h] at he
  exact he

theorem unramified_of_unique (p : X ⟶ Y)
    (H : ∀ {T D : Over Base} [IsAffine T.left] (f : D ⟶ T),
      SquareZero (pull f).toRingHom → ∀ (x y : T ⟶ X),
      f ≫ x = f ≫ y → x ≫ p = y ≫ p → x = y) :
    FormallyUnramified p.left := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ _ h x y he he'
  let T := Over.mk (x ≫ X.hom)
  let D := Over.mk (Spec.map φ ≫ T.hom)
  let f : D ⟶ T := Over.homMk (Spec.map φ) rfl
  let x' : T ⟶ X := Over.homMk x rfl
  have hy : y ≫ X.hom = x ≫ X.hom := by
    rw [← Over.w p,← Category.assoc,← Category.assoc,he']
  let y' : T ⟶ X := Over.homMk y hy
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec R))
  have hxy := H f (spec_squareZero φ h) x' y' (Over.OverMorphism.ext he)
    (Over.OverMorphism.ext he')
  exact congrArg (fun q : T ⟶ X => q.left) hxy

end NcCubic.Paper.RelativeScheme
