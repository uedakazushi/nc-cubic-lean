/- Degree-zero homogeneous derivations X_j ∂_l on the actual structure
sheaf, their restriction maps, and coordinates on each affine chart. -/
module
public import NcCubic.LiftingDivision
public import NcCubic.Geometry.ProjectiveBiderivationExt
public import NcCubic.Geometry.CanonicalEulerCoordinateEvaluation
public import NcCubic.Geometry.TangentRelative

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Geometry
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjEulerSequence
open ProjectiveCoordinateDerivatives CoordinateTwistFrame CanonicalEulerCoordinateEvaluation
attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {n : ℕ}

abbrev P (n : ℕ) := ProjectiveAmbient n
abbrev base (n : ℕ) : P n ⟶ Spec (CommRingCat.of ℂ) := projToSpecCoeff ℂ n

abbrev alg (U : (P n).Opens) : Algebra ℂ Γ(P n,U) :=
  (AffineSmoothness.coefficientMap (base n) U).toAlgebra

attribute [local instance] alg

def linear (j : Fin (n+1)) (U : (P n).Opens) :
    Γ((CanonicalTwistDuality.twist ℂ n 1 : (P n).Modules),U) :=
  restrictedDegreeSection 1 ⟨X j,isHomogeneous_X _ _⟩ U

theorem action_scale {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of ℂ)) {M : Y.Modules}
    (e : M ⟶ tangentSheaf f) (U : Y.Opens) (r : Γ(Y,U)) (s : Γ(M,U)) (a : Γ(Y,U)) :
    tangentSectionRelativeDerivation f U (Scheme.Modules.Hom.app e U (r • s)) a =
      r * tangentSectionRelativeDerivation f U (Scheme.Modules.Hom.app e U s) a := by
  have h : Scheme.Modules.Hom.app e U (r • s) = r • Scheme.Modules.Hom.app e U s :=
    map_smul (e.val.app (op U)).hom r s
  rw [h]
  exact tangentEvaluation_smul _ _ _ _ _

theorem action_res {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of ℂ)) {M : Y.Modules}
    (e : M ⟶ tangentSheaf f) {U V : Y.Opens} (h : V ≤ U) (s : Γ(M,U)) (a : Γ(Y,U)) :
    Y.presheaf.map (homOfLE h).op
      (tangentSectionRelativeDerivation f U (Scheme.Modules.Hom.app e U s) a) =
    tangentSectionRelativeDerivation f V
      (Scheme.Modules.Hom.app e V (M.val.map (homOfLE h).op s))
      (Y.presheaf.map (homOfLE h).op a) := by
  rw [tangentSectionRelativeDerivation_apply,tangentSectionRelativeDerivation_apply,
    tangentSectionDerivation_natural]
  apply congrArg (fun t => tangentSectionDerivation f V t _)
  exact (congrArg (fun g => g.hom s) (e.val.naturality (homOfLE h).op)).symm

def opD (j l : Fin (n+1)) (U : (P n).Opens) : Derivation ℂ Γ(P n,U) Γ(P n,U) :=
  tangentSectionRelativeDerivation (base n) U
    (Scheme.Modules.Hom.app (canonicalEulerField ℂ n l) U (linear j U))

theorem res_opD (j l : Fin (n+1)) {U V : (P n).Opens} (h : V ≤ U) (a : Γ(P n,U)) :
    (P n).presheaf.map (homOfLE h).op (opD j l U a) =
      opD j l V ((P n).presheaf.map (homOfLE h).op a) := by
  exact action_res (base n) (canonicalEulerField ℂ n l) h (linear j U) a

theorem linear_self (i : Fin (n+1)) :
    linear i (coordinateOpen i) = frameOne i (coordinateOpen i) le_rfl := by
  apply Subtype.ext
  funext x
  rw [frameOne_val]
  rfl

theorem linear_ratio (i j : Fin (n+1)) :
    linear j (coordinateOpen i) = coordinateRatio i j • linear i (coordinateOpen i) := by
  rw [linear_self]
  symm
  apply Subtype.ext
  funext x
  rw [smul_sections_apply,coordinateRatio_val,frameOne_val]
  change Localization.mk (X j : CubicPolynomial (n+1))
      (⟨X i,x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
    algebraMap (CubicPolynomial (n+1)) (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (X i) =
    algebraMap (CubicPolynomial (n+1)) (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) (X j)
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

theorem opD_ratio (i j l : Fin (n+1)) (a : Γ(P n,coordinateOpen i)) :
    opD j l (coordinateOpen i) a = coordinateRatio i j * opD i l (coordinateOpen i) a := by
  unfold opD
  rw [linear_ratio i j]
  exact action_scale (base n) (canonicalEulerField ℂ n l) _ _ _ _

theorem opD_x (i : Fin (n+1)) (j k : Fin n) :
    opD i (i.succAbove j) (coordinateOpen i) (coordinateRatio i (i.succAbove k)) =
      if j = k then 1 else 0 := by
  unfold opD
  rw [linear_self, tangentSectionRelativeDerivation_apply]
  have he := canonicalEulerField_frame_ratio i (i.succAbove k) (i.succAbove j)
    (coordinateOpen i) le_rfl
  have h : restrictedRatio i (i.succAbove k) (coordinateOpen i) le_rfl = coordinateRatio i (i.succAbove k) := by
    change (P n).presheaf.map (𝟙 (op (coordinateOpen i))) _ = _
    rw [(P n).presheaf.map_id]; rfl
  rw [h] at he
  simpa only [Fin.succAbove_right_inj, Fin.succAbove_ne, ite_false,
    mul_zero, sub_zero] using he

def coordinates (i : Fin (n+1)) : Frame Γ(P n,coordinateOpen i) (Fin n) where
  x j := coordinateRatio i (i.succAbove j)
  D j := opD i (i.succAbove j) (coordinateOpen i)
  dual j k := (opD_x i j k).trans (by split_ifs <;> rfl)
  gen := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨x,rfl⟩ := (ambientSectionsChartAlgEquiv i).surjective y
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq,AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul_X a j ha =>
      rw [map_mul,ambientSectionsChartAlgEquiv_X]
      exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨j,rfl⟩)

end NcCubic.Paper.Lifting
