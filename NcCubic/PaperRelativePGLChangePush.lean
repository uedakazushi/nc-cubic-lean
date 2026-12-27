/- Geometric pushforward for relative arrows that may change the
equation. We use the same biderivation test as PaperAutPush on every
common affine refinement of the source and target charts. -/
module
public import NcCubic.PaperRelativePGLChangeChart
public import NcCubic.PaperAutPush
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.LinearChange
open AlgebraicGeometry CategoryTheory Family MvPolynomial JacobiEquations
open CommRingCat (ofHom)
open SchemeAut (chartι over Restriction transformed linear_op)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

section
variable {N : ℕ} {A R : Type} [CommRing A] [CommRing R] {F G : Equation N A}
  {i j : Fin N} {B : Biderivation F i} {s : F.Chart i →+* R} (D : Restriction B s)
  (C' : Biderivation G j) (t : G.Chart j →+* R)
  (hc : ∀ a, s (F.chart i (C a)) = t (G.chart j (C a)))

include hc in
theorem coordinate (y : G.Chart j)
    (he : ∀ k, D.op (t (G.chart j (X k))) (t y) = t (C'.op (G.chart j (X k)) y))
    (x : G.Chart j) : D.op (t x) (t y) = t (C'.op x y) := by
  obtain ⟨p,rfl⟩ := G.chart_surjective j x
  induction p using MvPolynomial.induction_on with
  | C a => rw [← hc,D.rel,C'.const,map_zero]
  | add p q hp hq => rw [map_add,map_add,D.add,C'.add,map_add,hp,hq]
  | mul_X p k hp => rw [_root_.map_mul,_root_.map_mul,D.leibniz,C'.leibniz,map_add,
      _root_.map_mul,_root_.map_mul,hp,he]

include hc in
theorem entries
    (he : ∀ k l, D.op (t (G.chart j (X k))) (t (G.chart j (X l))) = t (C'.entry k l))
    (x y : G.Chart j) : D.op (t x) (t y) = t (C'.op x y) := by
  apply coordinate D C' t hc y _ x
  intro k
  rw [D.skew,C'.skew,map_neg,coordinate D C' t hc _ (fun l => he l k)]

end

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] (F G : Equation (n+1) A)
    (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form)

theorem transformed_homogeneous (i j : Fin (n+1)) (s : F.Chart i →+* R) (t : G.Chart j →+* R)
    (h : Spec.map (ofHom s) ≫ chartι F i ≫ map F G g hg = Spec.map (ofHom t) ≫ chartι G j)
    {d : ℕ} {p : Form (n+1) A} (hp : p.IsHomogeneous d) :
    s (F.chart i (transform g.1⁻¹ p)) = s (transformed F g.1 i j)^d * t (G.chart j p) := by
  have he : (s.comp (F.chart i)).comp (transform g.1⁻¹).toRingHom =
      dilate (t.comp (G.chart j)) (s (transformed F g.1 i j)) := by
    ext
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_C,
        dilate,eval₂Hom_C]
      exact transformed_constant F G g hg i j s t h _
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,transform_X,
        inv_inv,dilate,eval₂Hom_X']
      exact transformed_ratio F G g hg i j s t h _
  exact (DFunLike.congr_fun he p).trans (dilate_homogeneous _ _ hp)

def Pushes (φ : over F ≅ over G) (B : Bivector F) (C' : Bivector G) : Prop :=
  ∀ (i j : Fin (n+1)) {R : Type} [CommRing R] (s : F.Chart i →+* R) (t : G.Chart j →+* R),
    Spec.map (ofHom s) ≫ chartι F i ≫ φ.hom.left = Spec.map (ofHom t) ≫ chartι G j →
    ∀ (D : Restriction (B.bracket i) s) (x y : G.Chart j),
      D.op (t x) (t y) = t ((C'.bracket j).op x y)

theorem fixed_iff (φ : Aut (over F)) (B D : Bivector F) :
    Pushes F F φ.asIso B D ↔ SchemeAut.Pushes F φ B D := Iff.rfl

variable [Algebra ℂ A] (P Q : Exterior (n+1) A)

theorem alternating (M : GLN (n+1) A)
    (h : G.contract Q = bivectorTransform M (F.contract P)) (i j a b : Fin (n+1)) :
    let y := fun k => F.chart i (linearForm M.val k)
    let B := ((F.bivector P).bracket i).op
    y j * B (y a) (y b) - y a * B (y j) (y b) + y b * B (y j) (y a) =
      F.chart i (transform M⁻¹ (G.output Q j a b)) := by
  dsimp only
  rw [linear_op,linear_op,linear_op,Equation.output,Family.eulerWedge2,h]
  simp only [map_add,map_sub,_root_.map_mul,transform_X,inv_inv]
  ring

theorem pushes_of_contraction
    (h : G.contract Q = bivectorTransform g.1 (F.contract P)) :
    Pushes F G (overIso F G g hg) (F.bivector P) (G.bivector Q) := by
  intro i j R _ s t he D x y
  have hu := transformed_unit F G g hg i j s t he
  have hc := transformed_constant F G g hg i j s t he
  have hr := transformed_ratio F G g hg i j s t he
  apply entries D _ t hc _ x y
  intro k l
  apply (hu.pow 3).mul_left_cancel
  have hq := transformed_homogeneous F G g hg i j s t he ((G.output_readout Q).degree j k l)
  rw [← (G.encodes_bivector Q).entry,← hq]
  exact (D.denominator _ _ _ _ _ (hr k) (hr l)).trans
    (congrArg s (alternating F G P Q g.1 h i j k l))

theorem pushes :
    Pushes F G (overIso F G g hg) (F.bivector P) (G.bivector (Change.tensor g P)) := by
  apply pushes_of_contraction
  have h := Change.contraction_eq g F.form P
  rw [hg] at h
  exact h

end NcCubic.Paper.RelativePGL.LinearChange
