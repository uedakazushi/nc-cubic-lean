/- Gluing a morphism specified uniquely on local test objects.
Functions on arbitrary local algebras are used, so the construction
also controls nilpotent directions. -/
module
public import NcCubic.PaperRelativePGLStalk
public import NcCubic.PaperRelativeSchemeOpen
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit RelativeScheme
variable {S T Y : Over Base}

theorem test_ext {f g : S ⟶ Y}
    (h : ∀ (D : Over Base) [IsAffine D.left] [IsLocalRing (Global D)] (i : D ⟶ S),
      i ≫ f = i ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  exact test_local (S := S) (fun D _ _ i => congrArg Over.Hom.left (h D i))

theorem has_special [IsAffine T.left] [IsLocalRing (Global T)] :
    ∃ c : T.left, ∀ t : T.left, t ⤳ c := by
  have : IsLocalRing Γ(T.left,⊤) := inferInstanceAs (IsLocalRing (Global T))
  let f := inv T.left.toSpecΓ
  refine ⟨f (IsLocalRing.closedPoint Γ(T.left,⊤)),?_⟩
  intro t
  obtain ⟨u,rfl⟩ := f.surjective t
  exact (IsLocalRing.specializes_closedPoint u).map f.continuous

theorem through [IsAffine T.left] [IsLocalRing (Global T)] (i : T ⟶ S)
    {c : T.left} (hc : ∀ t : T.left, t ⤳ c) {U : S.left.Opens} (hu : i.left c ∈ U) :
    ∃ l : T ⟶ openObject (X := S) U, l ≫ inc U = i :=
  (through_iff _ _).mpr (by
    rintro _ ⟨t,rfl⟩
    exact ((hc t).map i.left.continuous).mem_open U.2 hu)

abbrev Test (S Y : Over Base) :=
  ∀ (T : Over Base) [IsAffine T.left] [IsLocalRing (Global T)], (T ⟶ S) → (T ⟶ Y) → Prop

def Solves (P : Test S Y) (p : T ⟶ S) (y : T ⟶ Y) :=
  ∀ (D : Over Base) [IsAffine D.left] [IsLocalRing (Global D)] (i : D ⟶ T), P D (i ≫ p) (i ≫ y)

theorem glue (P : Test S Y)
    (unique : ∀ (D : Over Base) [IsAffine D.left] [IsLocalRing (Global D)]
      (i : D ⟶ S) (u v : D ⟶ Y), P D i u → P D i v → u = v)
    (exists_near : ∀ s : S.left, ∃ U : S.left.Opens, s ∈ U ∧
      ∃ y : openObject (X := S) U ⟶ Y, Solves P (inc U) y) :
    ∃ y : S ⟶ Y, ∀ (D : Over Base) [IsAffine D.left] [IsLocalRing (Global D)]
      (i : D ⟶ S), P D i (i ≫ y) := by
  choose U hu y hy using exists_near
  have hU : iSup U = ⊤ := by
    ext x
    exact iff_of_true (TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hu x⟩) trivial
  let 𝒰 := S.left.openCoverOfIsOpenCover U hU
  let f : ∀ s, 𝒰.X s ⟶ Y.left := fun s => (y s).left
  have hf (s t : S.left) : pullback.fst (𝒰.f s) (𝒰.f t) ≫ f s =
      pullback.snd (𝒰.f s) (𝒰.f t) ≫ f t := by
    let a := pullback.fst (𝒰.f s) (𝒰.f t)
    let b := pullback.snd (𝒰.f s) (𝒰.f t)
    let R : Over Base := Over.mk (a ≫ 𝒰.f s ≫ S.hom)
    let l : R ⟶ openObject (X := S) (U s) := Over.homMk a rfl
    let r : R ⟶ openObject (X := S) (U t) := Over.homMk b
      (by change b ≫ 𝒰.f t ≫ S.hom = a ≫ 𝒰.f s ≫ S.hom
          rw [← Category.assoc,← Category.assoc,show b ≫ 𝒰.f t = a ≫ 𝒰.f s from pullback.condition.symm])
    have he : l ≫ inc (U s) = r ≫ inc (U t) := Over.OverMorphism.ext pullback.condition
    suffices h : l ≫ y s = r ≫ y t from congrArg Over.Hom.left h
    apply test_ext
    intro D _ _ i
    rw [← Category.assoc,← Category.assoc]
    apply unique D _ _ _ (hy s D (i ≫ l))
    rw [Category.assoc,he,← Category.assoc]
    exact hy t D _
  let g := 𝒰.glueMorphisms f hf
  have hg (s : S.left) : 𝒰.f s ≫ g = f s := 𝒰.ι_glueMorphisms f hf s
  let z : S ⟶ Y := Over.homMk g (by
    apply 𝒰.hom_ext
    intro s
    rw [← Category.assoc,hg s]
    exact Over.w (y s))
  have hz (s : S.left) : inc (U s) ≫ z = y s := Over.OverMorphism.ext (hg s)
  refine ⟨z,?_⟩
  intro D _ _ i
  obtain ⟨c,hc⟩ := has_special (T := D)
  let s := i.left c
  obtain ⟨l,hl⟩ := through i hc (hu s)
  rw [← hl,Category.assoc,hz]
  exact hy s D l

theorem of_affine (b : ∀ (T : Over Base) [IsAffine T.left], (T ⟶ S) → (T ⟶ Y))
    (natural : ∀ (T D : Over Base) [IsAffine T.left] [IsAffine D.left] (i : D ⟶ T) (x : T ⟶ S),
      i ≫ b T x = b D (i ≫ x)) :
    ∃ y : S ⟶ Y, ∀ (T : Over Base) [IsAffine T.left] (x : T ⟶ S), x ≫ y = b T x := by
  let P : Test S Y := fun D _ _ i w => w = b D i
  have h (s : S.left) : ∃ U : S.left.Opens, s ∈ U ∧
      ∃ y : openObject (X := S) U ⟶ Y, Solves P (inc U) y := by
    obtain ⟨U,hU,hs,-⟩ := exists_isAffineOpen_mem_and_subset (show s ∈ (⊤ : S.left.Opens) from trivial)
    have : IsAffine (openObject (X := S) U).left := hU
    exact ⟨U,hs,b _ (inc U),fun D _ _ i => natural _ D i (inc U)⟩
  obtain ⟨y,hy⟩ := glue P (fun _ _ _ _ _ _ u v => Eq.trans u (Eq.symm v)) h
  refine ⟨y,?_⟩
  intro T _ x
  apply test_ext
  intro D _ _ i
  rw [← Category.assoc,natural T D i x]
  exact hy D _

end NcCubic.Paper.RelativePGL
