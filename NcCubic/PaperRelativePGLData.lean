/- Coefficient charts for the two Zariski covers. Their framed
points have identical change-of-frame laws. -/
module
public import NcCubic.PaperRelativePGLMaps

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V : Over Base}

structure Framing (a : PointAction (RelativeGroup.object N) U) (p : U ⟶ V) where
  read : ∀ (T : Over Base) [IsAffine T.left], (T ⟶ U) → Representative N (Global T)
  equivariant : ∀ (T : Over Base) [IsAffine T.left] (g : T ⟶ RelativeGroup.object N)
    (x y : T ⟶ U), a.act g x = y ↔ Carries (RelativeGroup.value N T g) (read T x) (read T y)
  chart : Coeff N → V.left.Opens
  cover : ∀ s : V.left, ∃ d : Coeff N, s ∈ chart d
  lifts : ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ V) (d : Coeff N),
    Set.range x.left ⊆ chart d → ∃ z : T ⟶ U, z ≫ p = x
  same : ∀ (T : Over Base) [IsAffine T.left] (x y : T ⟶ U) (d : Coeff N),
    Set.range (x ≫ p).left ⊆ chart d →
      (x ≫ p = y ≫ p ↔ localClass (read T x) = localClass (read T y))

abbrev chartAt (f : V ⟶ Cubics N) (d : Coeff N) :=
  f.left ⁻¹ᵁ ((baseInclude N).left ⁻¹ᵁ coeffOpen d)

omit [NeZero N] in
theorem chart_cover (f : V ⟶ Cubics N) (s : V.left) : ∃ d : Coeff N, s ∈ chartAt f d := by
  have h : (baseInclude N).left (f.left s) ∈ ⨆ d : Coeff N, coeffOpen d :=
    by rw [coeff_cover]; exact trivial
  obtain ⟨d,hd⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨d,hd⟩

omit [NeZero N] in
theorem base_chart {T : Over Base} (x : T ⟶ Cubics N) (d : Coeff N) :
    Set.range x.left ⊆ chartAt (𝟙 _) d ↔ InBaseChart d x := by
  constructor <;> intro h <;> rintro _ ⟨t,rfl⟩ <;> exact h ⟨t,rfl⟩

omit [NeZero N] in
theorem pair_chart {T : Over Base} (x : T ⟶ Pairs N) (d : Coeff N) :
    Set.range x.left ⊆ chartAt (forgetPairs N) d ↔ InPairChart d x := by
  constructor <;> intro h <;> rintro _ ⟨t,rfl⟩ <;> exact h ⟨t,rfl⟩

variable (hN : 0 < N)

def baseFraming : Framing (action hN) (baseMap hN) where
  read _ _ x := zeroFrame (readBase hN x)
  equivariant _ _ := base_act_iff hN
  chart := chartAt (𝟙 _)
  cover := chart_cover _
  lifts T _ x d h := by
    obtain ⟨F,-,he⟩ := base_lift hN d x ((base_chart x d).mp h)
    obtain ⟨z,hz⟩ := (readBase_bijective hN T).surjective F
    exact ⟨z,by rw [baseMap_apply,hz,he]⟩
  same T _ x y d h := by
    rw [base_chart,baseMap_apply] at h
    rw [baseMap_apply,baseMap_apply]
    exact baseTarget_eq hN d _ _ h

def pairFraming : Framing (pairAction hN) (pairMap hN) where
  read _ _ x := (readPair hN x).val
  equivariant _ _ := pair_act_iff hN
  chart := chartAt (forgetPairs N)
  cover := chart_cover _
  lifts T _ x d h := by
    obtain ⟨F,-,he⟩ := pair_lift hN d x ((pair_chart x d).mp h)
    obtain ⟨z,hz⟩ := (readPair_bijective hN T).surjective F
    exact ⟨z,by rw [pairMap_apply,hz,he]⟩
  same T _ x y d h := by
    rw [pair_chart,pairMap_apply] at h
    rw [pairMap_apply,pairMap_apply]
    exact pairTarget_eq hN d _ _ h

end NcCubic.Paper.RelativePGL
