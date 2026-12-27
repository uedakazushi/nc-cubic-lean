/- Descent of the weighted action to genuine morphisms on the two
projective parameter spaces. -/
module
public import NcCubic.PaperRelativePGLLocalFrames
public import NcCubic.PaperRelativeSchemeMorphism

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {T S : Over Base}

theorem restrict {U W : T.left.Opens} (h : U ≤ W) :
    ∃ f : openObject (X := T) U ⟶ openObject (X := T) W, f ≫ inc W = inc U :=
  (through_iff _ _).mpr (by
    rintro _ ⟨t,rfl⟩
    exact h t.property)

theorem Splits.both {A B X Y : Over Base} {p : A ⟶ X} {q : B ⟶ Y}
    (hp : Splits p) (hq : Splits q) (x : T ⟶ X) (y : T ⟶ Y) (t : T.left) :
    ∃ W : T.left.Opens, t ∈ W ∧
      ∃ a : openObject (X := T) W ⟶ A, ∃ b : openObject (X := T) W ⟶ B,
        a ≫ p = inc W ≫ x ∧ b ≫ q = inc W ≫ y := by
  obtain ⟨U,hu,u,he⟩ := hp T x t
  obtain ⟨V,hv,v,hf⟩ := hq T y t
  obtain ⟨i,hi⟩ := restrict (T := T) (show U ⊓ V ≤ U from inf_le_left)
  obtain ⟨j,hj⟩ := restrict (T := T) (show U ⊓ V ≤ V from inf_le_right)
  exact ⟨U ⊓ V,⟨hu,hv⟩,i ≫ u,j ≫ v,by rw [Category.assoc,he,← Category.assoc,hi],
    by rw [Category.assoc,hf,← Category.assoc,hj]⟩

namespace Framing
variable {N : ℕ} [NeZero N] {U V : Over Base} {a : PointAction (RelativeGroup.object N) U}
  {p : U ⟶ V} (D : Framing a p)

def test (m : T ⟶ object N) (x : T ⟶ V) : Test T V := fun S _ _ i z =>
  ∀ (g : S ⟶ RelativeGroup.object N) (u : S ⟶ U),
    g ≫ project N = i ≫ m → u ≫ p = i ≫ x → z = a.act g u ≫ p

include D in
theorem exists_descent (m : T ⟶ object N) (x : T ⟶ V) :
    ∃ y : T ⟶ V, ∀ (S : Over Base) [IsAffine S.left] [IsLocalRing (Global S)]
      (i : S ⟶ T), test (a := a) (p := p) m x S i (i ≫ y) := by
  apply glue (test (a := a) (p := p) m x)
  · intro S _ _ i y z hy hz
    obtain ⟨g,hg⟩ := (project_splits N).lift (i ≫ m)
    obtain ⟨u,hu⟩ := D.splits.lift (i ≫ x)
    exact (hy g u hg hu).trans (hz g u hg hu).symm
  · intro t
    obtain ⟨W,hw,g,u,hg,hu⟩ := (project_splits N).both D.splits m x t
    refine ⟨W,hw,a.act g u ≫ p,?_⟩
    intro S _ _ i k v hk hv
    rw [← Category.assoc,a.natural]
    exact D.descends (by rw [Category.assoc,hg,hk,Category.assoc])
      (by rw [Category.assoc,hu,hv,Category.assoc])

def act (D : Framing a p) (m : T ⟶ object N) (x : T ⟶ V) : T ⟶ V :=
  (D.exists_descent m x).choose

theorem act_spec (m : T ⟶ object N) (x : T ⟶ V) [IsAffine S.left] [IsLocalRing (Global S)]
    (i : S ⟶ T) (g : S ⟶ RelativeGroup.object N) (u : S ⟶ U)
    (hg : g ≫ project N = i ≫ m) (hu : u ≫ p = i ≫ x) :
    i ≫ D.act m x = a.act g u ≫ p :=
  (D.exists_descent m x).choose_spec S i g u hg hu

theorem natural (f : S ⟶ T) (m : T ⟶ object N) (x : T ⟶ V) :
    f ≫ D.act m x = D.act (f ≫ m) (f ≫ x) := by
  apply test_ext
  intro R _ _ i
  obtain ⟨g,hg⟩ := (project_splits N).lift (i ≫ f ≫ m)
  obtain ⟨u,hu⟩ := D.splits.lift (i ≫ f ≫ x)
  rw [← Category.assoc,D.act_spec _ _ i g u hg hu]
  exact D.act_spec _ _ _ g u (by rw [Category.assoc,hg]) (by rw [Category.assoc,hu])

theorem equiv (g : T ⟶ RelativeGroup.object N) (u : T ⟶ U) :
    D.act (g ≫ project N) (u ≫ p) = a.act g u ≫ p := by
  apply test_ext
  intro S _ _ i
  rw [D.act_spec _ _ i (i ≫ g) (i ≫ u) (Category.assoc _ _ _) (Category.assoc _ _ _),
    ← Category.assoc i (a.act g u),a.natural]

theorem one (x : T ⟶ V) : D.act 1 x = x := by
  apply test_ext
  intro S _ _ i
  obtain ⟨u,hu⟩ := D.splits.lift (i ≫ x)
  rw [D.natural,MonObj.comp_one,← hu,← show (1 : S ⟶ RelativeGroup.object N) ≫
    project N = 1 from (projectGroup N S).map_one,D.equiv,a.one]

theorem mul (m n : T ⟶ object N) (x : T ⟶ V) :
    D.act (m*n) x = D.act m (D.act n x) := by
  apply test_ext
  intro S _ _ i
  obtain ⟨g,hg⟩ := (project_splits N).lift (i ≫ m)
  obtain ⟨k,hk⟩ := (project_splits N).lift (i ≫ n)
  obtain ⟨u,hu⟩ := D.splits.lift (i ≫ x)
  rw [D.natural,D.natural,D.natural,MonObj.comp_mul,← hu,← hg,← hk,← project_mul,
    D.equiv,D.equiv,D.equiv,a.mul]

def action (D : Framing a p) : PointAction (object N) V :=
  ⟨D.act,D.natural,D.one,D.mul⟩

def comparison (D : Framing a p) : PointAction.Map a D.action where
  group := project N
  objects := p
  one T := (projectGroup N T).map_one
  mul := project_mul
  equivariant g x := (D.equiv g x).symm

end Framing
end NcCubic.Paper.RelativePGL
