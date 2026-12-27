/- Every projective linear transformation admits Zariski-local
weighted lifts. The mixed matrix entries give a covering by
principal opens on any test scheme. -/
module
public import NcCubic.PaperRelativePGLGluing
public import NcCubic.PaperRelativePGLScheme
public import NcCubic.PaperRelativePGLNatural

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {X Y T : Over Base}

def Splits (p : X ⟶ Y) : Prop :=
  ∀ (T : Over Base) (x : T ⟶ Y) (t : T.left), ∃ U : T.left.Opens, t ∈ U ∧
    ∃ z : openObject (X := T) U ⟶ X, z ≫ p = inc U ≫ x

theorem Splits.lift {p : X ⟶ Y} (h : Splits p) [IsAffine T.left] [IsLocalRing (Global T)]
    (x : T ⟶ Y) : ∃ z : T ⟶ X, z ≫ p = x := by
  obtain ⟨t,ht⟩ := has_special (T := T)
  obtain ⟨U,hu,z,hz⟩ := h T x t
  obtain ⟨i,hi⟩ := through (𝟙 T) ht (U := U) hu
  exact ⟨i ≫ z,by rw [Category.assoc,hz,← Category.assoc,hi,Category.id_comp]⟩

variable {N : ℕ} [NeZero N]

theorem project_splits (N : ℕ) [NeZero N] : Splits (project N) := by
  intro T m t
  let x := value N T m
  let a : Fin N := 0
  let e : Fin N → Γ(T.left,⊤) := fun b => mixed x.val (a,b) (a,b)
  have hx : Ideal.span (Set.range e) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hs : ∑ b, e b = 1 := (x.property.trace a a).trans (ite_eq_left rfl)
    rw [← hs]
    exact Ideal.sum_mem _ fun b _ => Ideal.subset_span ⟨b,rfl⟩
  have ht : t ∈ ⨆ b, T.left.basicOpen (e b) := by rw [Charts.cover e hx]; exact trivial
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
  let U := T.left.basicOpen (e b)
  let j := inc (X := T) U
  let y := Point.base (pull j) x
  have hu : IsUnit (mixed y.val (a,b) (a,b)) := Charts.restrict_unit (e b)
  obtain ⟨g,hg,-⟩ := y.property.lift hu
  refine ⟨U,hb,(RelativeGroup.value N _).symm (RelativeGroup.Point.change g),?_⟩
  apply (value N _).injective
  rw [project_comp,MulEquiv.apply_symm_apply,projection_change,value_comp]
  exact Subtype.ext hg

theorem project_mul (x y : T ⟶ RelativeGroup.object N) :
    (x*y) ≫ project N = (x ≫ project N) * (y ≫ project N) := by
  apply (value N _).injective
  rw [project_comp,map_mul,map_mul,map_mul,project_comp,project_comp]

def projectGroup (N : ℕ) [NeZero N] (T : Over Base) :
    (T ⟶ RelativeGroup.object N) →* (T ⟶ object N) where
  toFun g := g ≫ project N
  map_mul' := project_mul
  map_one' := by
    apply (value N _).injective
    rw [project_comp,map_one,map_one,map_one]

end NcCubic.Paper.RelativePGL
