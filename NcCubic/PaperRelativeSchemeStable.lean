/- Stability of the smooth open under the quotient group.  The test
on affine schemes is extended to arbitrary schemes by pulling back
to every residue field. -/
module
public import NcCubic.PaperRelativeSchemeOpen
public import NcCubic.PaperRelativeSchemeRange

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit Family RelativeGroup RelativeAction
variable {N : ℕ} [NeZero N] (hN : 0 < N) {T : Over Base}

theorem smooth_iff [IsAffine T.left] (x : T ⟶ CoeffSpace N) :
    Set.range x.left ⊆ smoothOpen hN ↔ SmoothGradient (valueCubic N T x).val := by
  rw [range_eq]
  change Set.range _ ⊆ smoothLocus (genericForm N) ↔ _
  rw [← smooth_base_iff]
  have he : MvPolynomial.map (hom (CoefficientRing N) T x).toRingHom (genericForm N) =
      (valueCubic N T x).val := by
    have h := generic_specialization (valueCubic N T x)
    change MvPolynomial.map ((cubicPoints N (Global T)).symm
      (cubicPoints N _ (hom (CoefficientRing N) T x))).toRingHom _ = _ at h
    rwa [Equiv.symm_apply_apply] at h
  rw [he]

theorem base_stable : (fullAction N).Stable (baseInc hN) := by
  intro T g x
  apply (through_iff _ _).mpr
  rintro _ ⟨t,rfl⟩
  let f := atResidue T t
  have := residue_affine t
  have := residue_local t
  rw [← Set.singleton_subset_iff,← range_residue,PointAction.natural,smooth_iff,
    value_cubic_act]
  obtain ⟨k,hk⟩ := Point.lift (value N (residue T t) (f ≫ g))
  rw [← hk,Cubic.change]
  apply Change.smooth
  apply (smooth_iff hN _).mp
  exact (through_iff _ _).mp ⟨f ≫ x,Category.assoc _ _ _⟩

theorem pair_stable : (fullPairAction N).Stable (totalInc hN) := by
  intro T g x
  apply (through_iff _ _).mpr
  have hb := (through_iff _ _).mp (base_stable hN g (x ≫ projection hN))
  rw [Category.assoc,projection_inc,← Category.assoc,← forget_act] at hb
  rintro _ ⟨t,rfl⟩
  exact hb ⟨t,rfl⟩

def action : PointAction (object N) (BaseSpace hN) :=
  (fullAction N).restrict _ (base_stable hN)
def pairAction : PointAction (object N) (Total hN) :=
  (fullPairAction N).restrict _ (pair_stable hN)

theorem action_inc (g : T ⟶ object N) (x : T ⟶ BaseSpace hN) :
    (action hN).act g x ≫ baseInc hN = (fullAction N).act g (x ≫ baseInc hN) :=
  (fullAction N).restrict_comp _ _ _ _

theorem pairAction_inc (g : T ⟶ object N) (x : T ⟶ Total hN) :
    (pairAction hN).act g x ≫ totalInc hN = (fullPairAction N).act g (x ≫ totalInc hN) :=
  (fullPairAction N).restrict_comp _ _ _ _

theorem projection_act (g : T ⟶ object N) (x : T ⟶ Total hN) :
    (pairAction hN).act g x ≫ projection hN = (action hN).act g (x ≫ projection hN) := by
  rw [← cancel_mono (baseInc hN),Category.assoc,projection_inc,← Category.assoc,
    pairAction_inc,action_inc,forget_act,Category.assoc,Category.assoc,projection_inc]

end NcCubic.Paper.RelativeScheme
