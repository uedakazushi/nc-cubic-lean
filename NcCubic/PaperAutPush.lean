/- Compatibility of the action with the geometric pushforward of
bivectors. Both chart arrows are actual scheme morphisms. The test
includes arbitrary regular functions and arbitrary test algebras. -/
module
public import NcCubic.PaperAutChangeChart
public import NcCubic.PaperAutPushCoordinate
public import NcCubic.PaperAutTest
public import NcCubic.PaperAut

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory MvPolynomial Family JacobiEquations
open CommRingCat (ofHom)
open ProjectiveAut (group lift)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] (F : Equation (n+1) A)

theorem transformed_homogeneous
    (M : GLN (n+1) A) (hM : Matrix.ProjGenLinGroup.mk M ∈ group F)
    (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : F.Chart j →+* R)
    (h : Spec.map (ofHom s) ≫ chartι F i ≫ morphism F M hM = Spec.map (ofHom t) ≫ chartι F j)
    {d : ℕ} {p : Form (n+1) A} (hp : p.IsHomogeneous d) :
    s (F.chart i (transform M⁻¹ p)) = s (transformed F M i j)^d * t (F.chart j p) := by
  have he : (s.comp (F.chart i)).comp (transform M⁻¹).toRingHom =
      dilate (t.comp (F.chart j)) (s (transformed F M i j)) := by
    ext
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_C,
        dilate,eval₂Hom_C]
      exact transformed_constant F M hM i j s t h _
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_X,
        inv_inv,dilate,eval₂Hom_X']
      exact transformed_ratio F M hM i j s t h _
  exact (DFunLike.congr_fun he p).trans (dilate_homogeneous _ _ hp)

/-- The equality of brackets on common refinements of the standard
charts, tested along the graph of the scheme automorphism. -/
def Pushes (φ : Aut (over F)) (B C : Bivector F) : Prop :=
  ∀ (i j : Fin (n+1)) {R : Type} [CommRing R] (s : F.Chart i →+* R) (t : F.Chart j →+* R),
    Spec.map (ofHom s) ≫ chartι F i ≫ arrow F φ = Spec.map (ofHom t) ≫ chartι F j →
    ∀ (D : Restriction (B.bracket i) s) (x y : F.Chart j),
      D.op (t x) (t y) = t ((C.bracket j).op x y)

variable [Algebra ℂ A]

theorem pushes_of_contraction (g : group F) (P Q : Exterior (n+1) A)
    (h : F.contract Q = bivectorTransform (lift F g).1 (F.contract P)) :
    Pushes F (action F g) (F.bivector P) (F.bivector Q) := by
  intro i j R _ s t he D x y
  rw [action_eq] at he
  let M := (lift F g).1
  have hu := transformed_unit F M _ i j s t he
  have hc := transformed_constant F M _ i j s t he
  have hr := transformed_ratio F M _ i j s t he
  apply D.op_of_entries _ t hc _ x y
  intro k l
  apply (hu.pow 3).mul_left_cancel
  have hq := transformed_homogeneous F M _ i j s t he ((F.output_readout Q).degree j k l)
  rw [← (F.encodes_bivector Q).entry,← hq]
  exact (D.denominator _ _ _ _ _ (hr k) (hr l)).trans
    (congrArg s (alternating_linear_op F M P Q h i j k l))

theorem action_pushes (g : group F) (P : Exterior (n+1) A) :
    Pushes F (action F g) (F.bivector P) (F.bivector (Change.tensor (lift F g) P)) := by
  apply pushes_of_contraction
  have h := Change.contraction_eq (lift F g) F.form P
  rw [show Change.cubic (lift F g) F.form = F.form from ProjectiveAut.lift_mem F g] at h
  exact h

theorem equivalence_pushes (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1) (hLin : LinearAction.Linear F)
    (φ : Constant.aut F A) (P : Exterior (n+1) A) :
    let G := Constant.source F A
    Pushes G φ (G.bivector P) (G.bivector (Change.tensor (lift G (equivalence F hN hLin A φ)) P)) := by
  have h := action_pushes (Constant.source F A) (equivalence F hN hLin A φ) P
  rwa [← equivalence_symm F hN hLin A,MulEquiv.symm_apply_apply] at h

end NcCubic.Paper.SchemeAut
