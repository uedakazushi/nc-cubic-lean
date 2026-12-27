/- The projective stabilizer of a cubic as a scheme over the field.
The lift from PGL is forced by requiring the equation, including
its scalar, to be fixed. -/
module
public import NcCubic.PolarRelativePGL

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open Stacks.Groupoids
attribute [local instance] autGrp ptGrp
namespace Projective
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}


abbrev embedding := stabilizerMap F ≫ project (n + 1)

theorem fixes (m : T ⟶ RelativePGL.object (n + 1)) (z : T ⟶ pt) :
    (projectiveAction hN).act m (z ≫ point F hN ≫ baseMap hN) = z ≫ point F hN ≫ baseMap hN ↔
      ∃ k : T ⟶ AutScheme F, k ≫ embedding F = m := by
  rw [← Category.assoc]
  change (baseFraming hN).act m _ = _ ↔ _
  constructor
  · intro e
    obtain ⟨g,hg,he⟩ := (baseFraming hN).full m _ _ e
    obtain ⟨k,hk⟩ := (fixes_iff F hN g z).mp he
    exact ⟨k,by rw [embedding,← Category.assoc,hk,hg]⟩
  rintro ⟨k,rfl⟩
  rw [embedding,← Category.assoc,(baseFraming hN).equiv,
    (fixes_iff F hN _ z).mpr ⟨k,rfl⟩]

theorem embedding_mono : Mono (embedding F) := by
  let h := Nat.succ_pos n
  constructor
  intro T x y e
  rw [embedding,← Category.assoc,← Category.assoc] at e
  apply (cancel_mono (stabilizerMap F)).mp
  apply (baseFraming h).unique (x := toPoint T ≫ point F h) e
  exact ((fixes_iff F h _ (toPoint T)).mpr ⟨x,rfl⟩).trans
    ((fixes_iff F h _ (toPoint T)).mpr ⟨y,rfl⟩).symm

def orbit : RelativePGL.object (n + 1) ⟶ Cubics (n + 1) :=
  (projectiveAction hN).act (𝟙 _) (toPoint _ ≫ point F hN ≫ baseMap hN)

theorem orbit_iff (m : T ⟶ RelativePGL.object (n + 1)) (z : T ⟶ pt) :
    m ≫ orbit F hN = z ≫ point F hN ≫ baseMap hN ↔
      ∃ k : T ⟶ AutScheme F, k ≫ embedding F = m := by
  rw [orbit,PointAction.natural,Category.comp_id,← Category.assoc,
    RelativeFibre.unique (m ≫ toPoint _) z,fixes]

theorem stabilizer_square :
    IsPullback (embedding F) (toPoint _) (orbit F hN) (point F hN ≫ baseMap hN) := by
  have := embedding_mono F
  apply IsPullback.mk' ((orbit_iff F hN _ _).mpr ⟨𝟙 _,Category.id_comp _⟩)
  · exact fun _ _ _ e _ => (cancel_mono (embedding F)).mp e
  intro T m z e
  obtain ⟨k,hk⟩ := (orbit_iff F hN m z).mp e
  exact ⟨k,hk,RelativeFibre.unique _ _⟩

theorem scheme_stabilizer :
    IsPullback (embedding F).left (AutScheme F).hom (orbit F hN).left
      (point F hN ≫ baseMap hN).left :=
  (stabilizer_square F hN).map (Over.forget Base)

end Projective
end NcCubic.Paper.RelativeFibre
