/- The projective objects admit local frames. Above one chart,
equality of projective objects is equivalent to a change of
frame by the kernel of the weighted group projection. -/
module
public import NcCubic.PaperRelativePGLData
public import NcCubic.PaperRelativePGLSections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Framing
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U V T : Over Base}
  {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V} (D : Framing a p)

theorem neighborhood (x : T ⟶ V) (t : T.left) :
    ∃ W : T.left.Opens, t ∈ W ∧ IsAffineOpen W ∧
      ∃ d, Set.range (inc (X := T) W ≫ x).left ⊆ D.chart d := by
  obtain ⟨d,hd⟩ := D.cover (x.left t)
  obtain ⟨W,hW,ht,hw⟩ := exists_isAffineOpen_mem_and_subset
    (show t ∈ x.left ⁻¹ᵁ D.chart d from hd)
  refine ⟨W,ht,hW,d,?_⟩
  rintro _ ⟨s,rfl⟩
  exact hw s.property

include D in
theorem splits : Splits p := by
  intro T x t
  obtain ⟨W,ht,hW,d,hd⟩ := D.neighborhood x t
  have : IsAffine (openObject (X := T) W).left := hW
  exact ⟨W,ht,D.lifts _ (inc W ≫ x) d hd⟩

theorem kernel [IsAffine T.left] (x y : T ⟶ U) (d : Coeff N)
    (hx : Set.range (x ≫ p).left ⊆ D.chart d) (he : x ≫ p = y ≫ p) :
    ∃ g : T ⟶ RelativeGroup.object N, g ≫ project N = 1 ∧ a.act g x = y := by
  have h := (D.same T x y d hx).mp he
  have ha : Arrow 1 (D.read T x) (D.read T y) := by
    intro B _ _ _ f
    rw [Point.base_one,map_one,one_smul]
    exact congrArg (LocalTotal.base f.toRingHom) h
  obtain ⟨g,hg,he⟩ := arrow_lifts ha
  refine ⟨(RelativeGroup.value N T).symm g,?_,?_⟩
  · apply (value N T).injective
    rw [project_comp,MulEquiv.apply_symm_apply,hg,map_one]
  · rw [D.equivariant,MulEquiv.apply_symm_apply]
    exact he

theorem class_eq [IsAffine T.left] [IsLocalRing (Global T)] (x y : T ⟶ U) :
    x ≫ p = y ≫ p ↔ localClass (D.read T x) = localClass (D.read T y) := by
  obtain ⟨t,ht⟩ := has_special (T := T)
  obtain ⟨d,hd⟩ := D.cover ((x ≫ p).left t)
  apply D.same T x y d
  rintro _ ⟨s,rfl⟩
  exact ((ht s).map (x ≫ p).left.continuous).mem_open (D.chart d).2 hd

theorem class_act [IsAffine T.left] [IsLocalRing (Global T)]
    (g : T ⟶ RelativeGroup.object N) (x : T ⟶ U) :
    (localEquiv N (Global T)).symm (value N T (g ≫ project N)) • localClass (D.read T x) =
      localClass (D.read T (a.act g x)) := by
  have h := arrow_of_carries ((D.equivariant T g x _).mp rfl) (Global T) (AlgHom.id ℂ _)
  rw [project_comp]
  change _ • localClass ((D.read T x).base (RingHom.id _)) =
    localClass ((D.read T (a.act g x)).base (RingHom.id _)) at h
  rw [Representative.base_id,Representative.base_id] at h
  exact h

include D in
theorem descends [IsAffine T.left] [IsLocalRing (Global T)]
    {g k : T ⟶ RelativeGroup.object N} {x y : T ⟶ U}
    (hg : g ≫ project N = k ≫ project N) (hx : x ≫ p = y ≫ p) :
    a.act g x ≫ p = a.act k y ≫ p := by
  rw [D.class_eq,← D.class_act,← D.class_act,hg,(D.class_eq _ _).mp hx]

include D in
theorem faithful [IsAffine T.left] {g k : T ⟶ RelativeGroup.object N} {x : T ⟶ U}
    (hg : g ≫ project N = k ≫ project N) (hx : a.act g x = a.act k x) : g = k := by
  apply (RelativeGroup.value N T).injective
  apply arrow_unique ((D.equivariant T g x _).mp hx) ((D.equivariant T k x _).mp rfl)
  rw [← project_comp,← project_comp,hg]

end NcCubic.Paper.RelativePGL.Framing
