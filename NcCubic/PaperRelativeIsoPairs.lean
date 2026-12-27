/- Comparison with actual arrows of the PGL action groupoid on
Spec ℂ. Use projective classes of the equation with the inverse
weight on the tensor. -/
module
public import NcCubic.PaperRelativeIsoArrow
public import NcCubic.PaperRelativeSchemeAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open AlgebraicGeometry CategoryTheory Family RelativeScheme RelativePGL
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hN : 5 ≤ n+1)

local instance affine_complex : IsAffine (affine ℂ).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))

abbrev base := (coord ℂ).symm.toAlgHom
abbrev frame (x : affine ℂ ⟶ Total (Nat.succ_pos n)) :=
  (readPair (Nat.succ_pos n) x).val.base base.toRingHom

def evaluation (n : ℕ) : (affine ℂ ⟶ object (n+1)) ≃ Point (n+1) ℂ where
  toFun g := Point.base base (value (n+1) _ g)
  invFun m := (value (n+1) _).symm (Point.base (coord ℂ).toAlgHom m)
  left_inv g := by
    apply (value (n+1) (affine ℂ)).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun i => (coord ℂ).apply_symm_apply _)
  right_inv m := by
    dsimp only
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun i => (coord ℂ).symm_apply_apply _)

include hN in
theorem carries_iff (m : Point (n+1) (Global (affine ℂ)))
    (X Y : Representative (n+1) (Global (affine ℂ))) :
    Arrow m X Y ↔ GeometricArrow (Point.base base m)
      (X.base base.toRingHom) (Y.base base.toRingHom) := by
  refine ⟨fun h => (arrow_geometric hN _ _ _).mp h ℂ base,?_⟩
  intro h
  obtain ⟨g,hg,hc⟩ := (geometric_iff hN _ _ _).mp h
  have hm : (coord ℂ).toAlgHom.toRingHom.comp base.toRingHom = RingHom.id _ :=
    RingHom.ext (fun _ => (coord ℂ).apply_symm_apply _)
  have hx := hc.base (coord ℂ).toAlgHom
  rw [RelativeGroup.Point.base_change,← Representative.base_comp,← Representative.base_comp,
    hm,Representative.base_id,Representative.base_id] at hx
  have ha := arrow_of_carries hx
  rw [projection_change,← Point.base_change,hg] at ha
  have he : Point.base (coord ℂ).toAlgHom (Point.base base m) = m :=
    Subtype.ext (funext fun i => (coord ℂ).apply_symm_apply _)
  exact he ▸ ha

include hN in
theorem action_bijection (x y : affine ℂ ⟶ Total (Nat.succ_pos n)) :
    ∃ e : {φ // CarriesBivector (frame x) (frame y) φ} ≃
      {m : affine ℂ ⟶ object (n+1) //
        (projectivePairAction (Nat.succ_pos n)).act m (x ≫ pairMap (Nat.succ_pos n)) =
          y ≫ pairMap (Nat.succ_pos n)},
      ∀ φ, IsArrow (frame x) (frame y) φ.val (evaluation n (e φ).val) := by
  obtain ⟨e,he⟩ := arrow_bijection hN (frame x) (frame y)
  have h (m : affine ℂ ⟶ object (n+1)) :
      (projectivePairAction (Nat.succ_pos n)).act m (x ≫ pairMap (Nat.succ_pos n)) =
          y ≫ pairMap (Nat.succ_pos n) ↔
        GeometricArrow (evaluation n m) (frame x) (frame y) :=
    ((pairFraming (Nat.succ_pos n)).act_iff m x y).trans (carries_iff hN _ _ _)
  let f : {m : affine ℂ ⟶ object (n+1) //
      (projectivePairAction (Nat.succ_pos n)).act m (x ≫ pairMap (Nat.succ_pos n)) =
        y ≫ pairMap (Nat.succ_pos n)} ≃
      {m : Point (n+1) ℂ // GeometricArrow m (frame x) (frame y)} :=
    (evaluation n).subtypeEquiv h
  refine ⟨e.trans f.symm,fun φ => ?_⟩
  have hv : evaluation n (f.symm (e φ)).val = (e φ).val :=
    congrArg Subtype.val (f.apply_symm_apply (e φ))
  exact hv.symm ▸ he φ

include hN in
theorem pairs (x y : affine ℂ ⟶ Pairs (n+1)) :
    ∃ (u v : affine ℂ ⟶ Total (Nat.succ_pos n)),
      u ≫ pairMap (Nat.succ_pos n) = x ∧ v ≫ pairMap (Nat.succ_pos n) = y ∧
      ∃ e : {φ // CarriesBivector (frame u) (frame v) φ} ≃
        {m : affine ℂ ⟶ object (n+1) // (projectivePairAction (Nat.succ_pos n)).act m x = y},
        ∀ φ, IsArrow (frame u) (frame v) φ.val (evaluation n (e φ).val) := by
  have : IsLocalRing (Global (affine ℂ)) := (coord ℂ).toRingEquiv.isLocalRing
  obtain ⟨u,rfl⟩ := (pairFraming (Nat.succ_pos n)).splits.lift x
  obtain ⟨v,rfl⟩ := (pairFraming (Nat.succ_pos n)).splits.lift y
  exact ⟨u,v,rfl,rfl,action_bijection hN u v⟩

end NcCubic.Paper.RelativeIso
