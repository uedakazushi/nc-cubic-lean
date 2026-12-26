/- Gluing the universal property of a wide pullback over an open cover of the base. -/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {B X T : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (p : ∀ i, Y i ⟶ B) (q : X ⟶ B) (r : ∀ i, X ⟶ Y i)

def LiftOn (U : B.Opens) : Prop :=
  ∀ {T : Scheme.{u}} (g : T ⟶ B) (c : ∀ i, T ⟶ Y i),
    (∀ t, g t ∈ U) → (∀ i, c i ≫ p i = g) →
      ∃! l : T ⟶ X, l ≫ q = g ∧ ∀ i, l ≫ r i = c i

theorem glue_lifts {J : Type*} (U : J → B.Opens) (hU : iSup U = ⊤)
    (h : ∀ j, LiftOn p q r (U j))
    (g : T ⟶ B) (c : ∀ i, T ⟶ Y i) (hc : ∀ i, c i ≫ p i = g) :
    ∃! l : T ⟶ X, l ≫ q = g ∧ ∀ i, l ≫ r i = c i := by
  let V := fun j => g ⁻¹ᵁ U j
  have hV : iSup V = ⊤ := by
    rw [show iSup V = _ from (g.preimage_iSup U).symm, hU, g.preimage_top]
  let 𝒰 := T.openCoverOfIsOpenCover V hV
  have hg (j : J) (t : 𝒰.X j) : (𝒰.f j ≫ g) t ∈ U j := t.2
  have hj (j : J) := h j (𝒰.f j ≫ g) (fun i => 𝒰.f j ≫ c i) (hg j)
    (fun i => by simp [hc i])
  let l := fun j => (hj j).exists.choose
  have hl (j : J) : l j ≫ q = 𝒰.f j ≫ g ∧ ∀ i, l j ≫ r i = 𝒰.f j ≫ c i :=
    (hj j).exists.choose_spec
  have ho (j k : J) : pullback.fst (𝒰.f j) (𝒰.f k) ≫ l j =
      pullback.snd (𝒰.f j) (𝒰.f k) ≫ l k := by
    let a := pullback.fst (𝒰.f j) (𝒰.f k)
    let b := pullback.snd (𝒰.f j) (𝒰.f k)
    have he : a ≫ 𝒰.f j = b ≫ 𝒰.f k := pullback.condition
    refine (h j (a ≫ 𝒰.f j ≫ g) (fun i => a ≫ 𝒰.f j ≫ c i)
      (fun t => hg j (a t)) (fun i => by simp [hc i])).unique ?_ ?_
    · exact ⟨by rw [Category.assoc, (hl j).1], fun i => by rw [Category.assoc, (hl j).2]⟩
    · exact ⟨by rw [Category.assoc, (hl k).1, ← Category.assoc, ← he, Category.assoc],
        fun i => by rw [Category.assoc, (hl k).2, ← Category.assoc, ← he, Category.assoc]⟩
  refine ⟨𝒰.glueMorphisms l ho, ⟨?_, ?_⟩, ?_⟩
  · apply 𝒰.hom_ext
    intro j
    rw [← Category.assoc, 𝒰.ι_glueMorphisms l ho j, (hl j).1]
  · intro i
    apply 𝒰.hom_ext
    intro j
    rw [← Category.assoc, 𝒰.ι_glueMorphisms l ho j, (hl j).2]
  · rintro m ⟨hm,hn⟩
    apply 𝒰.hom_ext
    intro j
    rw [𝒰.ι_glueMorphisms l ho j]
    exact (hj j).unique ⟨by rw [Category.assoc, hm], fun i => by rw [Category.assoc, hn]⟩ (hl j)

def wideLimit (he : ∀ i, r i ≫ p i = q) {J : Type*} (U : J → B.Opens) (hU : iSup U = ⊤)
    (h : ∀ j, LiftOn p q r (U j)) :
    IsLimit (WidePullbackCone.mk q r he) := by
  let h' := fun t : WidePullbackCone p =>
    glue_lifts p q r U hU h t.base t.π t.condition
  exact WidePullbackCone.IsLimit.mk _ (fun t => (h' t).exists.choose)
    (fun t => (h' t).exists.choose_spec.1)
    (fun t => (h' t).exists.choose_spec.2)
    (fun t _ hm hn => (h' t).unique ⟨hm,hn⟩ (h' t).exists.choose_spec)

end NcCubic.Paper.CriticalCover
