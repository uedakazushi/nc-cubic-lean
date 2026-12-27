/- For D = R ×_{s,U} Z, composition identifies R ×_{s,U,t} D
both with D ×_Z D and with D ×_{U,t} R. These are identities of
schemes over the base, without a pointwise surjectivity assumption. -/
module
public import NcCubic.StackQuotientCancel

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient.Slice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {G : GroupoidScheme S}
variable {Z D T : Over S} {ι : Z ⟶ G.objects} {a : D ⟶ G.arrows} {b : D ⟶ Z}
    {d : T ⟶ G.arrows} {q : T ⟶ D}

theorem squares (h : IsPullback a b G.source ι)
    (k : IsPullback d q G.source (a ≫ G.target)) :
    ∃ x : T ⟶ D, IsPullback x q b b ∧ IsPullback x d (a ≫ G.target) G.target := by
  have w : d ≫ G.source = (q ≫ a) ≫ G.target := by rw [Category.assoc,k.w]
  let x := h.lift (G.compose d (q ≫ a) w) (q ≫ b)
    (by rw [groupoidCompose_source,Category.assoc,h.w,Category.assoc])
  have ha : x ≫ a = G.compose d (q ≫ a) w := h.lift_fst _ _ _
  have hb : x ≫ b = q ≫ b := h.lift_snd _ _ _
  have ht : x ≫ a ≫ G.target = d ≫ G.target := by
    rw [← Category.assoc,ha,groupoidCompose_target]
  have eqn {V : Over S} (u : V ⟶ T) :
      ∃ w' : (u ≫ d) ≫ G.source = ((u ≫ q) ≫ a) ≫ G.target,
        G.compose (u ≫ d) ((u ≫ q) ≫ a) w' = (u ≫ x) ≫ a := by
    simp only [Category.assoc,ha,groupoidCompose_pre]
    exact ⟨by rw [k.w],True.intro⟩
  have eqb {V : Over S} (u : V ⟶ T) : (u ≫ x) ≫ b = (u ≫ q) ≫ b := by
    rw [Category.assoc,hb,Category.assoc]
  refine ⟨x,IsPullback.mk' hb ?_ ?_,IsPullback.mk' ht ?_ ?_⟩
  · intro V u v h₁ h₂
    have e := eqn u
    rw [h₁,h₂] at e
    obtain ⟨w₁,e₁⟩ := e
    obtain ⟨w₂,e₂⟩ := eqn v
    exact k.hom_ext (unique_left _ _ _ w₁ w₂ (e₁.trans e₂.symm)) h₂
  · intro V y z hy
    have hf : (z ≫ a) ≫ G.source = (y ≫ a) ≫ G.source := by
      rw [Category.assoc,Category.assoc,h.w,← Category.assoc,← hy,Category.assoc]
    obtain ⟨g,hg,he⟩ := solve_left (G := G) _ _ hf
    let u := k.lift g z (by rw [hg,Category.assoc])
    have hd : u ≫ d = g := k.lift_fst _ _ _
    have hq : u ≫ q = z := k.lift_snd _ _ _
    refine ⟨u,h.hom_ext ?_ ?_,hq⟩
    · have e := eqn u
      rw [hd,hq] at e
      exact e.choose_spec.symm.trans he
    · rw [eqb,hq,hy]
  · intro V u v h₁ h₂
    have e := eqn u
    rw [h₁,h₂] at e
    obtain ⟨w₁,e₁⟩ := e
    obtain ⟨w₂,e₂⟩ := eqn v
    exact k.hom_ext h₂ (h.hom_ext (unique_right _ _ _ w₁ w₂ (e₁.trans e₂.symm))
      (by rw [← eqb,h₁,eqb]))
  · intro V y g hy
    obtain ⟨j,hj,he⟩ := solve_right (G := G) g (y ≫ a) (by rw [Category.assoc,hy])
    have hj' : j ≫ G.source = (y ≫ b) ≫ ι := by
      rw [← groupoidCompose_source G g j hj,he,Category.assoc,h.w,Category.assoc]
    let z := h.lift j (y ≫ b) hj'
    have hza : z ≫ a = j := h.lift_fst _ _ _
    have hzb : z ≫ b = y ≫ b := h.lift_snd _ _ _
    let u := k.lift g z (by rw [← Category.assoc,hza,hj])
    have hd : u ≫ d = g := k.lift_fst _ _ _
    have hq : u ≫ q = z := k.lift_snd _ _ _
    refine ⟨u,h.hom_ext ?_ ?_,hd⟩
    · have e := eqn u
      rw [hd,hq,hza] at e
      exact e.choose_spec.symm.trans he
    · rw [eqb,hq,hzb]

end NcCubic.Paper.StackQuotient.Slice
