/- Full faithfulness on arbitrary affine test schemes of the
comparison with the projective action. -/
module
public import NcCubic.PaperRelativePGLFrames

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativeAction Family
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] (hN : 0 < N) {T : Over Base} [IsAffine T.left]

theorem pair_act_carries (g : T ⟶ RelativeGroup.object N) (x : T ⟶ Total hN) :
    Carries (RelativeGroup.value N T g) (readPair hN x).val
      (readPair hN ((pairAction hN).act g x)).val := by
  constructor
  · change RelativeGroup.cubic _ (readBase hN _).form = (readBase hN _).form
    rw [compatible,compatible,pairAction_inc,value_pair_act]
    rfl
  · change RelativeGroup.tensor _ _ =
      (valuePair N T ((pairAction hN).act g x ≫ totalInc hN)).val.2
    rw [pairAction_inc,value_pair_act]
    rfl

theorem pair_act_iff (g : T ⟶ RelativeGroup.object N) (x y : T ⟶ Total hN) :
    (pairAction hN).act g x = y ↔
      Carries (RelativeGroup.value N T g) (readPair hN x).val (readPair hN y).val := by
  have he := pair_act_carries hN g x
  refine ⟨fun h => h ▸ he,fun h => (readPair_bijective hN T).injective ?_⟩
  exact Subtype.ext (Representative.ext (Equation.ext (he.1.symm.trans h.1)) (he.2.symm.trans h.2))

def zeroFrame (F : Equation N (Global T)) : Representative N (Global T) := ⟨F,0⟩

omit [IsAffine T.left] in
theorem tensor_zero (g : RelativeGroup.Point N (Global T)) : RelativeGroup.tensor g.val 0 = 0 := by
  apply RelativeGroup.tensor_ext
  intro B _ _ _ f
  obtain ⟨k,hk⟩ := RelativeGroup.Point.lift (RelativeGroup.Point.base f g)
  have hz : tensorBase f.toRingHom (0 : JacobiEquations.Exterior N (Global T)) = 0 := by
    simp [tensorBase]
  rw [RelativeGroup.tensor_base,hz]
  change RelativeGroup.tensor (RelativeGroup.Point.base f g).val 0 = 0
  rw [← hk,RelativeGroup.Point.change,RelativeGroup.tensor_raw,Change.tensor,map_zero,smul_zero]

theorem base_act_iff (g : T ⟶ RelativeGroup.object N) (x y : T ⟶ BaseSpace hN) :
    (action hN).act g x = y ↔
      Carries (RelativeGroup.value N T g) (zeroFrame (readBase hN x)) (zeroFrame (readBase hN y)) := by
  have he : (readBase hN ((action hN).act g x)).form =
      RelativeGroup.cubic (RelativeGroup.value N T g).val (readBase hN x).form := by
    change (valueCubic N T ((action hN).act g x ≫ baseInc hN)).val = _
    rw [action_inc,value_cubic_act]
    rfl
  exact ⟨fun h => ⟨he.symm.trans (congrArg (fun z => (readBase hN z).form) h),tensor_zero _⟩,
    fun h => (readBase_bijective hN T).injective (Equation.ext (he.trans h.1))⟩

def projectArrows (X Y : Representative N (Global T)) (p : (T ⟶ RelativeGroup.object N) → Prop)
    (hp : ∀ g, p g ↔ Carries (RelativeGroup.value N T g) X Y) :
    {g : T ⟶ RelativeGroup.object N // p g} ≃
      {m : T ⟶ object N // Arrow (value N T m) X Y} :=
  ((RelativeGroup.value N T).toEquiv.subtypeEquiv hp).trans
    ((arrows X Y).trans ((value N T).toEquiv.subtypeEquiv (fun _ => Iff.rfl)).symm)

omit [IsAffine T.left] in
theorem projectArrows_apply (X Y : Representative N (Global T))
    (p : (T ⟶ RelativeGroup.object N) → Prop)
    (hp : ∀ g, p g ↔ Carries (RelativeGroup.value N T g) X Y)
    (g : {g : T ⟶ RelativeGroup.object N // p g}) :
    (projectArrows X Y p hp g).val = g.val ≫ project N := by
  apply (value N T).injective
  rw [project_comp]
  exact MulEquiv.apply_symm_apply _ _

def pairArrows (x y : T ⟶ Total hN) :
    {g : T ⟶ RelativeGroup.object N // (pairAction hN).act g x = y} ≃
      {m : T ⟶ object N // Arrow (value N T m) (readPair hN x).val (readPair hN y).val} :=
  projectArrows _ _ _ (fun g => pair_act_iff hN g x y)

def baseArrows (x y : T ⟶ BaseSpace hN) :
    {g : T ⟶ RelativeGroup.object N // (action hN).act g x = y} ≃
      {m : T ⟶ object N // Arrow (value N T m) (zeroFrame (readBase hN x)) (zeroFrame (readBase hN y))} :=
  projectArrows _ _ _ (fun g => base_act_iff hN g x y)

end NcCubic.Paper.RelativePGL
