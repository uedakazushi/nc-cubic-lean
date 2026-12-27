/- Every projective arrow between two framed objects lifts uniquely
to a weighted arrow. Local existence uses the normalized coefficient
chart and the mixed matrix chart. Uniqueness gives descent on the base. -/
module
public import NcCubic.PaperRelativePGLDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V T : Over Base} {a : PointAction (RelativeGroup.object N) U}
  {p : U ⟶ V} (D : Framing a p)

theorem local_full (m : T ⟶ object N) (x y : T ⟶ U)
    (h : D.act m (x ≫ p) = y ≫ p) (t : T.left) :
    ∃ W : T.left.Opens, t ∈ W ∧ ∃ k : openObject (X := T) W ⟶ RelativeGroup.object N,
      k ≫ project N = inc W ≫ m ∧ a.act k (inc W ≫ x) = inc W ≫ y := by
  obtain ⟨O,ho,l,hl⟩ := project_splits N T m t
  obtain ⟨d,hd⟩ := D.cover ((y ≫ p).left t)
  obtain ⟨W,hW,ht,hw⟩ := exists_isAffineOpen_mem_and_subset
    (show t ∈ O ⊓ (y ≫ p).left ⁻¹ᵁ D.chart d from ⟨ho,hd⟩)
  obtain ⟨f,hf⟩ := restrict (T := T) (show W ≤ O from fun _ e => (hw e).1)
  let i := inc (X := T) W
  let g := f ≫ l
  have hg : g ≫ project N = i ≫ m := by dsimp only [g,i]; rw [Category.assoc,hl,← Category.assoc,hf]
  have he : a.act g (i ≫ x) ≫ p = (i ≫ y) ≫ p := by
    rw [← D.equiv,hg,Category.assoc,← D.natural,h,Category.assoc]
  have hi : Set.range (a.act g (i ≫ x) ≫ p).left ⊆ D.chart d := by
    rw [he]
    rintro _ ⟨s,rfl⟩
    exact (hw s.property).2
  have : IsAffine (openObject (X := T) W).left := hW
  obtain ⟨r,hr,hr'⟩ := D.kernel _ _ d hi he
  refine ⟨W,ht,r*g,?_,?_⟩
  · rw [project_mul,hr,one_mul,hg]
  · rw [a.mul]
    exact hr'

theorem full (m : T ⟶ object N) (x y : T ⟶ U) (h : D.act m (x ≫ p) = y ≫ p) :
    ∃ g : T ⟶ RelativeGroup.object N, g ≫ project N = m ∧ a.act g x = y := by
  let P : Test T (RelativeGroup.object N) := fun _ _ _ i g =>
    g ≫ project N = i ≫ m ∧ a.act g (i ≫ x) = i ≫ y
  have hl (t : T.left) : ∃ W : T.left.Opens, t ∈ W ∧
      ∃ g : openObject (X := T) W ⟶ RelativeGroup.object N, Solves P (inc W) g := by
    obtain ⟨W,ht,k,hk,he⟩ := D.local_full m x y h t
    refine ⟨W,ht,k,?_⟩
    intro S _ _ i
    exact ⟨by rw [Category.assoc,hk,Category.assoc],
      by rw [Category.assoc i (inc W) x,← a.natural,he,Category.assoc]⟩
  obtain ⟨g,hg⟩ := glue P (fun _ _ _ _ _ _ u v =>
    D.faithful (u.1.trans v.1.symm) (u.2.trans v.2.symm)) hl
  refine ⟨g,test_ext ?_,test_ext ?_⟩
  · intro S _ _ i
    rw [← Category.assoc]
    exact (hg S i).1
  · intro S _ _ i
    rw [a.natural]
    exact (hg S i).2

include D in
theorem unique {g k : T ⟶ RelativeGroup.object N} {x : T ⟶ U}
    (hg : g ≫ project N = k ≫ project N) (hx : a.act g x = a.act k x) : g = k := by
  apply test_ext
  intro S _ _ i
  exact D.faithful (by rw [Category.assoc,hg,Category.assoc]) (x := i ≫ x)
    (by rw [← a.natural,← a.natural,hx])

end NcCubic.Paper.RelativePGL.Framing
