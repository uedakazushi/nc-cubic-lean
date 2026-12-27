/- Solving a triangle of generalized arrows, at every test scheme.
The intermediate object in the groupoid is not fixed in advance. -/
module
public import StacksFrontier.AlgebraicGeometry.Groupoids.FieldExtensionEvaluation
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Compose

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
variable {T : Over S} (a b c : T ⟶ G.arrows)

theorem solve_left (h : b ≫ G.source = c ≫ G.source) :
    ∃ a : T ⟶ G.arrows, ∃ w : a ≫ G.source = b ≫ G.target,
      G.compose a b w = c := by
  let x : G.Evaluation T := c ≫ G.source
  let y : G.Evaluation T := b ≫ G.target
  let z : G.Evaluation T := c ≫ G.target
  let f : x ⟶ y := ⟨b,h,rfl⟩
  let g : x ⟶ z := ⟨c,rfl,rfl⟩
  let k := inv f ≫ g
  exact ⟨k.arrow, k.source_eq, congrArg GroupoidScheme.EvaluationHom.arrow
    (show f ≫ k = g from IsIso.hom_inv_id_assoc f g)⟩

theorem solve_right (h : a ≫ G.target = c ≫ G.target) :
    ∃ b : T ⟶ G.arrows, ∃ w : a ≫ G.source = b ≫ G.target,
      G.compose a b w = c := by
  let x : G.Evaluation T := c ≫ G.source
  let y : G.Evaluation T := a ≫ G.source
  let z : G.Evaluation T := c ≫ G.target
  let f : y ⟶ z := ⟨a,rfl,h⟩
  let g : x ⟶ z := ⟨c,rfl,rfl⟩
  let k := g ≫ inv f
  exact ⟨k.arrow,k.target_eq.symm,congrArg GroupoidScheme.EvaluationHom.arrow
    (show k ≫ f = g by simp [k])⟩

theorem unique_left (w : a ≫ G.source = b ≫ G.target) (w' : c ≫ G.source = b ≫ G.target)
    (h : G.compose a b w = G.compose c b w') : a = c := by
  have ht : a ≫ G.target = c ≫ G.target := by
    rw [← groupoidCompose_target G a b w,h,groupoidCompose_target]
  let x : G.Evaluation T := b ≫ G.source
  let y : G.Evaluation T := b ≫ G.target
  let z : G.Evaluation T := c ≫ G.target
  let f : x ⟶ y := ⟨b,rfl,rfl⟩
  let u : y ⟶ z := ⟨a,w,ht⟩
  let v : y ⟶ z := ⟨c,w',rfl⟩
  have he : f ≫ u = f ≫ v := GroupoidScheme.EvaluationHom.ext h
  exact congrArg GroupoidScheme.EvaluationHom.arrow ((cancel_epi f).mp he)

theorem unique_right (w : a ≫ G.source = b ≫ G.target) (w' : a ≫ G.source = c ≫ G.target)
    (h : G.compose a b w = G.compose a c w') : b = c := by
  have hs : b ≫ G.source = c ≫ G.source := by
    rw [← groupoidCompose_source G a b w,h,groupoidCompose_source]
  let x : G.Evaluation T := c ≫ G.source
  let y : G.Evaluation T := a ≫ G.source
  let z : G.Evaluation T := a ≫ G.target
  let f : y ⟶ z := ⟨a,rfl,rfl⟩
  let u : x ⟶ y := ⟨b,hs,w.symm⟩
  let v : x ⟶ y := ⟨c,rfl,w'.symm⟩
  have he : u ≫ f = v ≫ f := GroupoidScheme.EvaluationHom.ext h
  exact congrArg GroupoidScheme.EvaluationHom.arrow ((cancel_mono f).mp he)

end NcCubic.Paper.StackQuotient.Slice
