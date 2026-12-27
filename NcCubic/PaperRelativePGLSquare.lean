/- Choosing a generator of the cubic is independent of the tensor.
The square of projectivization and forgetting is cartesian on the
schemes of objects and on the schemes of arrows. -/
module
public import NcCubic.PaperRelativePGLCartesian
public import NcCubic.PaperRelativeSchemePresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {T : Over Base} (hN : 0 < N)

abbrev projectiveAction := (baseFraming hN).action
abbrev projectivePairAction := (pairFraming hN).action

theorem projective_forget (m : T ⟶ object N) (z : T ⟶ Pairs N) :
    (projectivePairAction hN).act m z ≫ forgetPairs N =
      (projectiveAction hN).act m (z ≫ forgetPairs N) := by
  apply test_ext
  intro D _ _ i
  obtain ⟨g,hg⟩ := (project_splits N).lift (i ≫ m)
  obtain ⟨x,hx⟩ := (pairFraming hN).splits.lift (i ≫ z)
  rw [← Category.assoc,PointAction.natural,PointAction.natural,
    ← Category.assoc i z,← hg,← hx,Category.assoc x,forget_eq,← Category.assoc x]
  change (pairFraming hN).act _ _ ≫ _ = (baseFraming hN).act _ _
  rw [Framing.equiv,Framing.equiv,Category.assoc,forget_eq,← Category.assoc,projection_act]

def forgetProjective : PointAction.Map (projectivePairAction hN) (projectiveAction hN) :=
  PointAction.same _ _ (forgetPairs N) (fun m z => projective_forget hN m z)

theorem ext {x y : T ⟶ Total hN}
    (h : x ≫ pairMap hN = y ≫ pairMap hN)
    (k : x ≫ RelativeScheme.projection hN = y ≫ RelativeScheme.projection hN) : x = y := by
  have e : (pairFraming hN).act 1 (x ≫ pairMap hN) = y ≫ pairMap hN := by
    rw [Framing.one,h]
  obtain ⟨g,hg,he⟩ := (pairFraming hN).full 1 x y e
  have hj : g = 1 := by
    apply (baseFraming hN).unique (x := x ≫ RelativeScheme.projection hN)
    · exact hg.trans (projectGroup N T).map_one.symm
    · rw [PointAction.one,← projection_act,he,k]
  rw [hj,PointAction.one] at he
  exact he

theorem lift_of_frame (u : T ⟶ Total hN) (y : T ⟶ BaseSpace hN)
    (h : (u ≫ pairMap hN) ≫ forgetPairs N = y ≫ baseMap hN) :
    ∃ z : T ⟶ Total hN, z ≫ pairMap hN = u ≫ pairMap hN ∧
      z ≫ RelativeScheme.projection hN = y := by
  rw [Category.assoc,forget_eq,← Category.assoc] at h
  have e : (baseFraming hN).act 1 ((u ≫ RelativeScheme.projection hN) ≫ baseMap hN) =
      y ≫ baseMap hN := by rw [Framing.one,h]
  obtain ⟨g,hg,he⟩ := (baseFraming hN).full _ _ _ e
  refine ⟨(pairAction hN).act g u,?_,by rw [projection_act,he]⟩
  rw [← (pairFraming hN).equiv,hg,Framing.one]

theorem object_square :
    IsPullback (pairMap hN) (RelativeScheme.projection hN) (forgetPairs N) (baseMap hN) := by
  apply IsPullback.mk' (forget_eq hN)
  · exact fun _ _ _ => ext hN
  intro T x y e
  let P : Test T (Total hN) := fun _ _ _ i z =>
    z ≫ pairMap hN = i ≫ x ∧ z ≫ RelativeScheme.projection hN = i ≫ y
  have hn (t : T.left) : ∃ W : T.left.Opens, t ∈ W ∧
      ∃ z : openObject (X := T) W ⟶ Total hN, Solves P (inc W) z := by
    obtain ⟨W,ht,u,hu⟩ := (pairFraming hN).splits T x t
    obtain ⟨z,hz,hz'⟩ := lift_of_frame hN u (inc W ≫ y)
      (by rw [hu,Category.assoc,e,Category.assoc])
    refine ⟨W,ht,z,?_⟩
    intro D _ _ i
    exact ⟨by rw [Category.assoc,hz,hu,Category.assoc],by rw [Category.assoc,hz',Category.assoc]⟩
  obtain ⟨z,hz⟩ := glue P (fun _ _ _ _ _ _ u v =>
    ext hN (u.1.trans v.1.symm) (u.2.trans v.2.symm)) hn
  exact ⟨z,test_ext (fun D _ _ i => (Category.assoc _ _ _).symm.trans (hz D i).1),
    test_ext (fun D _ _ i => (Category.assoc _ _ _).symm.trans (hz D i).2)⟩

theorem cartesian :
    RelativeFibre.Cartesian (pairFraming hN).comparison.hom (RelativeScheme.forget hN).hom
      (forgetProjective hN).hom (baseFraming hN).comparison.hom :=
  RelativeFibre.natural_square (pairFraming hN).comparison (RelativeScheme.forget hN)
    (forgetProjective hN) (baseFraming hN).comparison rfl rfl rfl
    ((object_square hN).map (Over.forget Base))

end NcCubic.Paper.RelativePGL
